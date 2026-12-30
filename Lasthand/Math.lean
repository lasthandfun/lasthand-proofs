/-
The program's money maths, transcribed from `anchor/programs/lasthand/src/` (math.rs, constants.rs, buyback.rs,
rewards.rs, positions.rs). Over `Nat`: no overflow here; that every Rust intermediate fits its type is proved apart,
in `Fits.lean`. `none` where the Rust returns `None` for a reason other than overflow (a `checked_sub`).
`formal/diff` runs the real Rust and these definitions on the same inputs.
-/
namespace Lasthand

/-! ### constants.rs -/
def SUPPLY : Nat := 1000000000000000
def VSOL : Nat := 130000000000
def HATCH_TOKENS : Nat := SUPPLY / 5
def BPS : Nat := 10000
def KEEPER_BPS : Nat := 10
def CREATOR_BPS : Nat := 10
def OPEN_FEE_BPS : Nat := 1000
def OPEN_SECS : Nat := 30
def UNLOCK_SECS : Nat := 600
def TRANSFERRED_EXTRA_BPS : Nat := 40
def BUYBACK_SHARE_BPS : Nat := 2500
def SCALE : Nat := 1000000000000000000
def SYNC_TIP_BPS : Nat := 1000
def BUYBACK_CHUNK_PPM : Nat := 2496
def BUYBACK_WINDOW_SECS : Nat := 3600
def BUYBACK_MIN_CHUNK : Nat := 10000000
def BUYBACK_TIP_BPS : Nat := 50
def MAX_MARK_FEE_BPS : Nat := 200
def MAX_BID : Nat := SUPPLY * 15 / 1000 * VSOL / SUPPLY
def MIN_BID : Nat := 10000000

/-- Rust's `div_ceil`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

structure Rates where
  platform : Nat
  pot : Nat
deriving Repr, DecidableEq

/-- `FEE_TIERS`. -/
def tiers : List Rates := [⟨20, 20⟩, ⟨50, 130⟩, ⟨60, 360⟩]

def flatBps (r : Rates) : Nat := r.platform + KEEPER_BPS + CREATOR_BPS

/-! ### math.rs: fees -/
structure Fees where
  total : Nat
  platform : Nat
  keeper : Nat
  creator : Nat
  pot : Nat
deriving Repr, DecidableEq

def flatShares (a : Nat) (r : Rates) : Nat × Nat × Nat :=
  (a * r.platform / BPS, a * KEEPER_BPS / BPS, a * CREATOR_BPS / BPS)

/-- The fees once the total is known: the three flat shares floored, the pot takes the rest (`checked_sub`s). -/
def feesOf (total gross : Nat) (r : Rates) : Option Fees :=
  let p := gross * r.platform / BPS
  let k := gross * KEEPER_BPS / BPS
  let c := gross * CREATOR_BPS / BPS
  if p + k + c ≤ total then some ⟨total, p, k, c, total - p - k - c⟩ else none

def fees (a : Nat) (r : Rates) : Option Fees :=
  feesOf (ceilDiv (a * (flatBps r + r.pot)) BPS) a r

/-- `secs` can't be negative here; the Rust gives 0 then, as it does from OPEN_SECS on. -/
def openFeeBps (secs : Nat) : Nat :=
  if secs < OPEN_SECS then OPEN_FEE_BPS * (OPEN_SECS - secs) / OPEN_SECS else 0

/-! ### math.rs: the curve -/
/-- Tokens out for `net` lamports at reserves `x`, `y`. -/
def buyOut (net x y : Nat) : Nat := net * y / (x + net)
/-- Lamports out for `t` tokens at reserves `x`, `y`. -/
def sellOut (t x y : Nat) : Nat := t * x / (y + t)

structure Buy where
  tokensOut : Nat
  net : Nat
  fees : Fees
  openFee : Nat
deriving Repr, DecidableEq

def quoteBuyAt (solIn realSol reserve openBps : Nat) (r : Rates) : Option Buy :=
  match fees solIn r with
  | none => none
  | some f =>
    let openFee := ceilDiv (solIn * openBps) BPS
    if f.total + openFee ≤ solIn then
      let net := solIn - f.total - openFee
      some ⟨buyOut net (VSOL + realSol) reserve, net, f, openFee⟩
    else none

structure Part where
  tokens : Nat
  bps : Nat
deriving Repr, DecidableEq

def exitFeeBps (label : Nat) (r : Rates) : Nat := r.pot + label * 4 / 5
def transferredFeeBps (r : Rates) : Nat := r.pot + TRANSFERRED_EXTRA_BPS

def light (ps : List Part) : Nat := (ps.map fun p => p.tokens * p.bps).sum
def partTokens (ps : List Part) : Nat := (ps.map fun p => p.tokens).sum

def sellTotal (gross t : Nat) (ps : List Part) (r : Rates) : Nat :=
  ceilDiv (gross * (flatBps r * t + light ps)) (t * BPS)

def sellFees (gross t : Nat) (ps : List Part) (r : Rates) : Option Fees :=
  if t = 0 then fees gross r else feesOf (sellTotal gross t ps r) gross r

structure Sell where
  gross : Nat
  solOut : Nat
  fees : Fees
deriving Repr, DecidableEq

def quoteSellParts (t realSol reserve : Nat) (ps : List Part) (r : Rates) : Option Sell :=
  let gross := sellOut t (VSOL + realSol) reserve
  match sellFees gross t ps r with
  | none => none
  | some f => if f.total ≤ gross then some ⟨gross, gross - f.total, f⟩ else none

def markFee (marked : Bool) (bps gross : Nat) : Nat :=
  if marked then ceilDiv (gross * min bps MAX_MARK_FEE_BPS) BPS else 0

/-! ### math.rs: the Hatch -/
def hatchX1 (q : Nat) : Nat := (VSOL * SUPPLY + (SUPPLY - q - 1)) / (SUPPLY - q)
def hatchCost (q : Nat) : Nat := ceilDiv (q * hatchX1 q) (SUPPLY - q)

structure Outcome where
  tokens : Nat
  solUsed : Nat
  curveSol : Nat
  pot : Nat
deriving Repr, DecidableEq

/-- `while q > 0 && hatch_cost(q)? > bid_total { q -= 1 }` -/
def backOff (bid : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => if hatchCost (q + 1) > bid then backOff bid q else q + 1

/-- `s`: the isqrt's result (proved against any integer square root; `isqrt` below for running it). -/
def guess (root : Nat) : Nat :=
  min (SUPPLY - 2 * VSOL * SUPPLY * 2 ^ 26 / (root + VSOL * 2 ^ 26)) (HATCH_TOKENS - 1)

def radicand (bid : Nat) : Nat := (VSOL * VSOL + 4 * (bid - 2) * VSOL) * 2 ^ 52

def outcome (q used : Nat) : Option Outcome :=
  let curve := hatchX1 q - VSOL
  if curve ≤ used then some ⟨q, used, curve, used - curve⟩ else none

/-- `isqrt` as a parameter: the theorems hold for any function that is an integer square root. -/
def settleHatch (isqrt : Nat → Nat) (bid : Nat) : Option Outcome :=
  if bid = 0 then some ⟨0, 0, 0, 0⟩
  else if bid ≥ hatchCost HATCH_TOKENS then outcome HATCH_TOKENS (hatchCost HATCH_TOKENS)
  else outcome (backOff bid (guess (isqrt (radicand bid)))) bid

def hatchTokensOf (bid total tokens : Nat) : Nat := bid * tokens / total
def hatchUsedOf (bid total used : Nat) : Nat := ceilDiv (bid * used) total

/-- `hatch_share`: (tokens, refund). -/
def hatchShare (bid total used tokens : Nat) : Nat × Nat :=
  if total = 0 then (0, 0) else (hatchTokensOf bid total tokens, bid - hatchUsedOf bid total used)

/-- `elapsed` clamped to 0.. by the Rust. -/
def vested (tokens elapsed : Nat) : Nat := tokens * min elapsed UNLOCK_SECS / UNLOCK_SECS

/-! ### buyback.rs -/
def buybackCap (realSol elapsed : Nat) : Nat :=
  (VSOL + realSol) * BUYBACK_CHUNK_PPM * min elapsed BUYBACK_WINDOW_SECS / (1000000 * BUYBACK_WINDOW_SECS)
def buybackTip (chunk : Nat) : Nat := chunk * BUYBACK_TIP_BPS / BPS

/-! ### rewards.rs -/
def buybackShare (a : Nat) : Nat := a * BUYBACK_SHARE_BPS / BPS
def forfeitShare (owed trimmed before : Nat) : Nat :=
  if before = 0 then 0 else owed * min trimmed before / before

/-! ### positions.rs -/
def take (tokens cost n : Nat) : Nat × Nat × Nat :=
  if n = 0 ∨ tokens = 0 then (tokens, cost, 0)
  else let c := cost * n / tokens; (tokens - n, cost - c, c)

end Lasthand
