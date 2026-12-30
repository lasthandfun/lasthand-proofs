/-
The whole money ledger of one coin: every instruction that moves lamports or tokens, in any order, any number of times,
by anyone. `Inv` is what state.rs promises of the coin account; it holds at launch and after every step.

Read with the program: each `Step` cites its handler. What the steps leave open is left open on purpose and can only
make the theorems stronger: who signs, when, which buckets tokens sit in (`n`, `m`, `t` below are any numbers), what
the rent check decides, what a mark adds. What they rely on is in README.md.
-/
import Lasthand.Fees
import Lasthand.Curve
import Lasthand.Hatch
import Lasthand.Rewards
namespace Lasthand

structure Bid where
  amount : Nat
  claimed : Nat
  refunded : Bool
deriving Repr, DecidableEq

structure St where
  /-- the coin account's lamports above its rent -/
  lamports : Nat
  realSol : Nat
  platform : Nat
  keeper : Nat
  creator : Nat
  creatorOut : Bool
  r : R
  settled : Bool
  hatchSol : Nat
  hatchUsed : Nat
  hatchTokens : Nat
  solLeft : Nat
  tokLeft : Nat
  bids : List Bid
  reserve : Nat
  /-- tokens really in the vault -/
  vault : Nat
  /-- tokens really in wallets -/
  circ : Nat
  burned : Nat

/-- launch.rs: the whole supply in the vault, nothing else. -/
def St.launch : St :=
  ⟨0, 0, 0, 0, 0, false, ⟨0, 0, 0, 0, []⟩, false, 0, 0, 0, 0, 0, [], SUPPLY, SUPPLY, 0, 0⟩

def St.share (s : St) (b : Bid) : Nat := (hatchShare b.amount s.hatchSol s.hatchUsed s.hatchTokens).1
def St.refund (s : St) (b : Bid) : Nat := (hatchShare b.amount s.hatchSol s.hatchUsed s.hatchTokens).2
/-- hatch.rs: what a claim refunds now, `.min(hatch_sol_left)` included. -/
def St.refundNow (s : St) (b : Bid) : Nat := if b.refunded then 0 else min (s.refund b) s.solLeft
/-- hatch.rs: what a claim sends now, `.min(hatch_tokens_left)` included. -/
def St.sendNow (s : St) (b : Bid) (elapsed : Nat) : Nat :=
  min (vested (s.share b) elapsed - b.claimed) s.tokLeft

/-- trade.rs `accrue`. -/
def St.accrue (s : St) (f : Fees) : St :=
  { s with
    platform := s.platform + f.platform
    keeper := s.keeper + f.keeper
    creator := s.creator + (if s.creatorOut then 0 else f.creator)
    r := addToPot s.r (if s.creatorOut then f.pot + f.creator else f.pot) }

/-- trade.rs `forfeit_creator`. -/
def St.forfeitCreator (s : St) : St :=
  { s with r := addToPot s.r s.creator, creator := 0, creatorOut := true }

def Fees.withMark (f : Fees) (m : Nat) : Fees := { f with pot := f.pot + m, total := f.total + m }

/-- hatch.rs: the last bid closing returns the dust to the curve and the pot. -/
def St.dust (s : St) : St :=
  { s with reserve := s.reserve + s.tokLeft, r := addToPot s.r s.solLeft, tokLeft := 0, solLeft := 0 }

/-- A position's touch, then `m` patient tokens, then the forfeit spread: hatch.rs's claim and trade.rs's sell. -/
def R.join (c : R) (pre post : List Pos) (p : Pos) (n t m : Nat) : R :=
  let p1 : Pos := ⟨n, c.rpt, (settlePos c.rpt p).owed - forfeit c p t⟩
  distribute (reweigh (touch c pre post p n t) pre post p1 m) (forfeit c p t)

/-- A touch, then the forfeit (less `tip`) spread. -/
def R.touched (c : R) (pre post : List Pos) (p : Pos) (n t tip : Nat) : R :=
  distribute (touch c pre post p n t) (forfeit c p t - tip)

/-- trade.rs `process_buy`, before the position. -/
def St.bought (s : St) (solIn : Nat) (q : Buy) : St :=
  let s1 : St := { s with
    lamports := s.lamports + solIn, realSol := s.realSol + q.net, reserve := s.reserve - q.tokensOut,
    vault := s.vault - q.tokensOut, circ := s.circ + q.tokensOut }
  let s2 := s1.accrue q.fees
  { s2 with r := addToPot s2.r q.openFee }

/-- trade.rs `process_sell`, the position done (`c`), before the creator's forfeit; `k` the mark's part. -/
def St.sold (s : St) (t k : Nat) (q : Sell) (c : R) : St :=
  let s1 : St := { s with
    lamports := s.lamports - (q.solOut - k), realSol := s.realSol - q.gross, reserve := s.reserve + t,
    vault := s.vault + t, circ := s.circ - t, r := c }
  s1.accrue (q.fees.withMark k)

/-- patience.rs: what a claim pays. -/
def R.paysOut (c : R) (p : Pos) (t : Nat) : Nat := (settlePos c.rpt p).owed - forfeit c p t

/-- patience.rs `process_sync_position`: the caller's tip. -/
def R.tip (c : R) (p : Pos) (t : Nat) (own : Bool) : Nat :=
  if own then 0 else forfeit c p t * SYNC_TIP_BPS / BPS

/-- buyback.rs: tokens burned for a chunk. -/
def St.burns (s : St) (chunk : Nat) : Nat := buyOut (chunk - buybackTip chunk) (VSOL + s.realSol) s.reserve

inductive Step : St → St → Prop
  /-- anyone can send lamports to the coin account -/
  | gift (s : St) (n : Nat) : Step s { s with lamports := s.lamports + n }
  /-- …and tokens to the vault -/
  | giftTokens (s : St) (t : Nat) (h : t ≤ s.circ) : Step s { s with circ := s.circ - t, vault := s.vault + t }
  /-- …and burn their own -/
  | burnOwn (s : St) (t : Nat) (h : t ≤ s.circ) : Step s { s with circ := s.circ - t }
  /-- positions.rs `load_record` -/
  | openPos (s : St) : Step s { s with r := { s.r with ps := ⟨0, 0, 0⟩ :: s.r.ps } }
  /-- positions.rs `close_record`: emptied, nothing owed -/
  | closePos (s : St) (pre post : List Pos) (d : Nat) (h : s.r.ps = pre ++ ⟨0, d, 0⟩ :: post) :
      Step s { s with r := { s.r with ps := pre ++ post } }
  /-- …closed, and opened again by the next buy -/
  | reopenPos (s : St) (pre post : List Pos) (d : Nat) (h : s.r.ps = pre ++ ⟨0, d, 0⟩ :: post) :
      Step s { s with r := { s.r with ps := pre ++ ⟨0, 0, 0⟩ :: post } }
  /-- hatch.rs `process_bid`, a first bid: `MIN_BID ≤ total ≤ MAX_BID` -/
  | bid (s : St) (a : Nat) (h : s.settled = false) (hc : MIN_BID ≤ a ∧ a ≤ MAX_BID) :
      Step s { s with lamports := s.lamports + a, hatchSol := s.hatchSol + a, solLeft := s.solLeft + a,
                      bids := ⟨a, 0, false⟩ :: s.bids }
  /-- …and a raised one -/
  | raise (s : St) (a : Nat) (pre post : List Bid) (b : Bid) (h : s.settled = false) (hb : s.bids = pre ++ b :: post)
      (hc : 0 < a ∧ MIN_BID ≤ b.amount + a ∧ b.amount + a ≤ MAX_BID) :
      Step s { s with lamports := s.lamports + a, hatchSol := s.hatchSol + a, solLeft := s.solLeft + a,
                      bids := pre ++ { b with amount := b.amount + a } :: post }
  /-- hatch.rs `settle`, for any integer square root -/
  | settle (s : St) (isqrt : Nat → Nat) (o : Outcome) (h : s.settled = false)
      (ho : settleHatch isqrt s.hatchSol = some o) :
      Step s { s with realSol := s.realSol + o.curveSol, reserve := s.reserve - o.tokens, r := addToPot s.r o.pot,
                      solLeft := s.solLeft - o.solUsed, hatchUsed := o.solUsed, hatchTokens := o.tokens,
                      tokLeft := o.tokens, settled := true }
  /-- hatch.rs `process_claim`: what's due and unlocked; `pays` is the rent check's answer. -/
  | claim (s : St) (pre post : List Bid) (b : Bid) (elapsed : Nat) (pays : Bool) (h : s.settled = true)
      (hb : s.bids = pre ++ b :: post) :
      Step s { s with
        lamports := s.lamports - (if pays then s.refundNow b else 0),
        solLeft := s.solLeft - (if pays then s.refundNow b else 0),
        vault := s.vault - s.sendNow b elapsed,
        circ := s.circ + s.sendNow b elapsed,
        tokLeft := s.tokLeft - s.sendNow b elapsed,
        bids := pre ++ ⟨b.amount, b.claimed + s.sendNow b elapsed, b.refunded || pays⟩ :: post }
  /-- …closing a bid that's been paid everything -/
  | closeBid (s : St) (pre post : List Bid) (b : Bid) (h : s.settled = true) (hb : s.bids = pre ++ b :: post)
      (hd : s.share b ≤ b.claimed) (hr : b.refunded = true) (hlast : pre ++ post ≠ []) :
      Step s { s with bids := pre ++ post }
  /-- …the last one returning the dust -/
  | closeLast (s : St) (b : Bid) (h : s.settled = true) (hb : s.bids = [b])
      (hd : s.share b ≤ b.claimed) (hr : b.refunded = true) :
      Step s ({ s with bids := [] } : St).dust
  /-- hatch.rs `process_claim`, its tokens joining the position: `touch`, then maybe patient tokens, then `distribute` -/
  | joinPos (s : St) (pre post : List Pos) (p : Pos) (n t m : Nat) (hp : s.r.ps = pre ++ p :: post) :
      Step s { s with r := s.r.join pre post p n t m }
  /-- trade.rs `process_buy`: the fees, then the position touched, the forfeit spread last -/
  | buy (s : St) (solIn o : Nat) (rt : Rates) (q : Buy) (pre post : List Pos) (p : Pos) (n t : Nat)
      (h : s.settled = true) (hq : quoteBuyAt solIn s.realSol s.reserve o rt = some q)
      (hp : s.r.ps = pre ++ p :: post) :
      Step s { s.bought solIn q with r := (s.bought solIn q).r.touched pre post p n t 0 }
  /-- trade.rs `process_sell`: touch, pay out, apply (`m` patient tokens left), spread the forfeit, accrue the fees
  (the mark's `k` in the pot's part; `sol_out > 0` is checked), and if it's the creator, their share too -/
  | sell (s : St) (t k : Nat) (rt : Rates) (parts : List Part) (q : Sell) (pre post : List Pos) (p : Pos) (n u m : Nat)
      (isCreator : Bool) (h : s.settled = true) (ht0 : 0 < t) (ht : t ≤ s.circ)
      (hq : quoteSellParts t s.realSol s.reserve parts rt = some q) (hk : k < q.solOut)
      (hp : s.r.ps = pre ++ p :: post) :
      Step s (if isCreator then (s.sold t k q (s.r.join pre post p n u m)).forfeitCreator
              else s.sold t k q (s.r.join pre post p n u m))
  /-- collect.rs: any part of what's owed to the platform and the keeper (the program pays each all or nothing) -/
  | collect (s : St) (a b : Nat) (ha : a ≤ s.platform) (hb : b ≤ s.keeper) :
      Step s { s with lamports := s.lamports - (a + b), platform := s.platform - a, keeper := s.keeper - b }
  /-- claim_creator.rs -/
  | claimCreator (s : St) (a : Nat) (ha : a ≤ s.creator) :
      Step s { s with lamports := s.lamports - a, creator := s.creator - a }
  /-- patience.rs `process_claim_rewards`: touch, spread the forfeit, pay everything owed -/
  | claimRewards (s : St) (pre post : List Pos) (p : Pos) (n t : Nat) (hp : s.r.ps = pre ++ p :: post) :
      Step s { s with
        lamports := s.lamports - s.r.paysOut p t,
        r := { s.r.touched pre post p n t 0 with
          pot := s.r.pot - s.r.paysOut p t, ps := pre ++ ⟨n, s.r.rpt, 0⟩ :: post } }
  /-- patience.rs `process_sync_position`: touch, spread the forfeit less the tip, pay the tip -/
  | sync (s : St) (pre post : List Pos) (p : Pos) (n t : Nat) (own : Bool) (hp : s.r.ps = pre ++ p :: post) :
      Step s { s with
        lamports := s.lamports - s.r.tip p t own,
        r := { s.r.touched pre post p n t (s.r.tip p t own) with pot := s.r.pot - s.r.tip p t own } }
  /-- buyback.rs `process_buyback_burn`, for any chunk up to the buyback's share -/
  | buyback (s : St) (chunk : Nat) (h : s.settled = true) (hc : chunk ≤ s.r.buyback) :
      Step s { s with
        lamports := s.lamports - buybackTip chunk, realSol := s.realSol + (chunk - buybackTip chunk),
        reserve := s.reserve - s.burns chunk, vault := s.vault - s.burns chunk, burned := s.burned + s.burns chunk,
        r := { s.r with pot := s.r.pot - chunk, buyback := s.r.buyback - chunk } }

inductive Steps : St → St → Prop
  | refl (s : St) : Steps s s
  | tail {s t u : St} : Steps s t → Step t u → Steps s u

theorem Steps.one {s t : St} (h : Step s t) : Steps s t := .tail (.refl s) h
theorem Steps.trans {s t u : St} (h : Steps s t) (g : Steps t u) : Steps s u := by
  induction g with
  | refl => exact h
  | tail _ st ih => exact .tail ih st

/-! ### What holds -/

def St.refundDue (s : St) (b : Bid) : Nat := if b.refunded then 0 else s.refund b
def St.tokensDue (s : St) (b : Bid) : Nat := s.share b - b.claimed

/-- state.rs, `Coin`: the liabilities a coin's lamports cover. -/
def St.owes (s : St) : Nat := s.realSol + s.platform + s.keeper + s.creator + s.r.pot + s.solLeft

structure Inv (s : St) : Prop where
  /-- the coin account holds every lamport it owes -/
  sol : s.owes ≤ s.lamports
  /-- the vault holds the curve's tokens and the bidders' -/
  vault : s.reserve + s.tokLeft ≤ s.vault
  /-- no more tokens than the supply, wherever they are -/
  supply : s.reserve + s.tokLeft + s.circ + s.burned ≤ SUPPLY
  /-- k never below what the curve opened with -/
  k : VSOL * SUPPLY ≤ (VSOL + s.realSol) * s.reserve
  /-- the holders' rewards and the buyback are in the pot -/
  rewards : RInv s.r 0
  /-- while hatching, the escrow is exactly the bids and the curve is untouched -/
  hatching : s.settled = false → s.reserve = SUPPLY ∧ s.realSol = 0 ∧ s.tokLeft = 0
    ∧ s.solLeft = s.hatchSol ∧ (s.bids.map Bid.amount).sum = s.hatchSol
    ∧ ∀ b ∈ s.bids, b.claimed = 0 ∧ b.refunded = false
  /-- after it, every refund still due is in the escrow… -/
  refunds : s.settled = true → (s.bids.map s.refundDue).sum ≤ s.solLeft
  /-- …and every token still due is in the vault -/
  tokens : s.settled = true → (s.bids.map s.tokensDue).sum ≤ s.tokLeft
  /-- no bid is paid more tokens than its share -/
  paid : s.settled = true → ∀ b ∈ s.bids, b.claimed ≤ s.share b

theorem inv_launch : Inv St.launch := by
  refine ⟨by simp [St.owes, St.launch], by simp [St.launch], by simp [St.launch], by simp [St.launch], ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, by simp [St.launch], by simp [St.launch, dues]⟩
  · intro _; simp [St.launch]
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

theorem Inv.reserve_pos {s : St} (h : Inv s) : 0 < s.reserve := by
  have hk := h.k
  rcases Nat.eq_zero_or_pos s.reserve with h0 | h0
  · rw [h0, Nat.mul_zero] at hk
    exact absurd hk (by decide)
  · exact h0

theorem vx_pos (n : Nat) : 0 < VSOL + n := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right VSOL n)

/-- Any sell of tokens that exist is covered by SOL that's really there. -/
theorem Inv.sell_covered {s : St} (h : Inv s) {t : Nat} (ht : 0 < t) (hc : t ≤ s.circ) :
    sellOut t (VSOL + s.realSol) s.reserve ≤ s.realSol :=
  sell_le_realSol ht h.k (by have := h.supply; omega)

/-! Frames: steps that leave a part alone. -/

theorem hatch_frame {s s' : St} (e1 : s'.settled = s.settled) (e2 : s'.hatchSol = s.hatchSol)
    (e3 : s'.hatchUsed = s.hatchUsed) (e4 : s'.hatchTokens = s.hatchTokens) (e5 : s'.bids = s.bids)
    (e6 : s'.solLeft = s.solLeft) (e7 : s'.tokLeft = s.tokLeft) (h : Inv s) :
    (s'.settled = true → (s'.bids.map s'.refundDue).sum ≤ s'.solLeft)
    ∧ (s'.settled = true → (s'.bids.map s'.tokensDue).sum ≤ s'.tokLeft)
    ∧ (s'.settled = true → ∀ b ∈ s'.bids, b.claimed ≤ s'.share b) := by
  have a : s'.refundDue = s.refundDue := by
    funext b; simp [St.refundDue, St.refund, e2, e3, e4]
  have b : s'.tokensDue = s.tokensDue := by
    funext b; simp [St.tokensDue, St.share, e2, e3, e4]
  have c : s'.share = s.share := by
    funext b; simp [St.share, e2, e3, e4]
  rw [a, b, c, e1, e5, e6, e7]
  exact ⟨h.refunds, h.tokens, h.paid⟩

/-- For steps that only touch lamports, fees, the pot, or the curve after settling. -/
theorem inv_of {s s' : St} (h : Inv s) (hsol : s'.owes ≤ s'.lamports) (hv : s'.reserve + s'.tokLeft ≤ s'.vault)
    (hs : s'.reserve + s'.tokLeft + s'.circ + s'.burned ≤ SUPPLY)
    (hk : VSOL * SUPPLY ≤ (VSOL + s'.realSol) * s'.reserve) (hr : RInv s'.r 0)
    (e1 : s'.settled = s.settled) (e2 : s'.hatchSol = s.hatchSol)
    (e3 : s'.hatchUsed = s.hatchUsed) (e4 : s'.hatchTokens = s.hatchTokens) (e5 : s'.bids = s.bids)
    (e6 : s'.solLeft = s.solLeft) (e7 : s'.tokLeft = s.tokLeft)
    (hh : s.settled = false → s'.reserve = s.reserve ∧ s'.realSol = s.realSol) : Inv s' := by
  have hf := hatch_frame e1 e2 e3 e4 e5 e6 e7 h
  refine ⟨hsol, hv, hs, hk, hr, ?_, hf.1, hf.2.1, hf.2.2⟩
  intro hset
  rw [e1] at hset
  have := h.hatching hset
  rw [e2, e5, e6, e7, (hh hset).1, (hh hset).2]
  exact this

/-! `accrue` and `forfeit_creator` move lamports between liabilities; nothing is lost or made. -/

theorem accrue_owes (s : St) (f : Fees) (hf : f.platform + f.keeper + f.creator + f.pot = f.total) :
    (s.accrue f).owes = s.owes + f.total := by
  unfold St.accrue St.owes
  simp only [addToPot_pot]
  cases s.creatorOut <;> simp <;> omega

theorem forfeitCreator_owes (s : St) : s.forfeitCreator.owes = s.owes := by
  unfold St.forfeitCreator St.owes
  simp only [addToPot_pot]
  omega

theorem rinv_pay {c : R} {pend a : Nat} (h : RInv c (pend + a)) : RInv { c with pot := c.pot - a } pend := by
  have hb := h.buyback_le
  have hs := h.solvent
  refine ⟨h.elig, h.debt, ?_⟩
  simp only [Nat.sub_mul]
  rw [Nat.add_mul] at hs
  omega

/-! ### Sums over the bids -/

theorem sum_split {α : Type} (f : α → Nat) (pre post : List α) (b : α) :
    ((pre ++ b :: post).map f).sum = (pre.map f).sum + f b + (post.map f).sum := by
  simp [List.map_append, List.sum_append, List.sum_cons]; omega

theorem refundDue_le {s : St} (h : Inv s) (hs : s.settled = true) {b : Bid} {pre post : List Bid}
    (hb : s.bids = pre ++ b :: post) : s.refundDue b ≤ s.solLeft := by
  have := h.refunds hs
  rw [hb, sum_split] at this
  omega

theorem tokensDue_le {s : St} (h : Inv s) (hs : s.settled = true) {b : Bid} {pre post : List Bid}
    (hb : s.bids = pre ++ b :: post) : s.tokensDue b ≤ s.tokLeft := by
  have := h.tokens hs
  rw [hb, sum_split] at this
  omega

/-- A refund is never cut short by the escrow: the `.min(hatch_sol_left)` never bites. -/
theorem refund_in_full {s : St} (h : Inv s) (hs : s.settled = true) {b : Bid} {pre post : List Bid}
    (hb : s.bids = pre ++ b :: post) : s.refundNow b = s.refundDue b := by
  have hle := refundDue_le h hs hb
  unfold St.refundNow St.refundDue at *
  split
  · rfl
  · rename_i hr
    simp only [hr] at hle
    exact Nat.min_eq_left (by simpa using hle)

/-- Nor are the tokens: the `.min(hatch_tokens_left)` never bites. -/
theorem send_in_full {s : St} (h : Inv s) (hs : s.settled = true) {b : Bid} {pre post : List Bid}
    (hb : s.bids = pre ++ b :: post) (e : Nat) : s.sendNow b e = vested (s.share b) e - b.claimed := by
  have hle := tokensDue_le h hs hb
  have hv := vested_le (s.share b) e
  unfold St.sendNow St.tokensDue at *
  exact Nat.min_eq_left (by omega)

/-- And ten minutes after the settle, a claim sends every token the bid bought. -/
theorem send_all {s : St} (h : Inv s) (hs : s.settled = true) {b : Bid} {pre post : List Bid}
    (hb : s.bids = pre ++ b :: post) {e : Nat} (he : 600 ≤ e) : b.claimed + s.sendNow b e = s.share b := by
  rw [send_in_full h hs hb, vested_all he]
  have := h.paid hs b (by rw [hb]; simp)
  omega

theorem refunds_list (amts : List Nat) (T U : Nat) (hsum : amts.sum = T) (hu : U ≤ T) (N : Nat) :
    (amts.map fun a => (hatchShare a T U N).2).sum + U ≤ T := by
  rcases Nat.eq_zero_or_pos T with h0 | h0
  · have e : (fun a => (hatchShare a T U N).2) = fun _ => 0 := by funext a; simp [hatchShare, h0]
    rw [e]
    have : (amts.map fun _ => 0).sum = 0 := by
      clear hsum e
      induction amts with
      | nil => rfl
      | cons a as ih => simpa using ih
    omega
  · have e : (fun a => (hatchShare a T U N).2) = fun a => a - hatchUsedOf a T U := by
      funext a; simp only [hatchShare, Nat.pos_iff_ne_zero.1 h0, ite_false]
    rw [e, ← hsum]
    exact refunds_le_escrow (by omega) (by omega)

theorem shares_list (amts : List Nat) (T U : Nat) (hsum : amts.sum = T) (N : Nat) :
    (amts.map fun a => (hatchShare a T U N).1).sum ≤ N := by
  rcases Nat.eq_zero_or_pos T with h0 | h0
  · have e : (fun a => (hatchShare a T U N).1) = fun _ => 0 := by funext a; simp [hatchShare, h0]
    rw [e]
    have : (amts.map fun _ => 0).sum = 0 := by
      clear hsum e
      induction amts with
      | nil => rfl
      | cons a as ih => simpa using ih
    omega
  · have e : (fun a => (hatchShare a T U N).1) = fun a => hatchTokensOf a T N := by
      funext a; simp only [hatchShare, Nat.pos_iff_ne_zero.1 h0, ite_false]
    rw [e, ← hsum]
    exact shares_le_sold (by omega)

/-! ### Every step keeps it -/

theorem buy_tokens {s : St} (h : Inv s) (n : Nat) :
    buyOut n (VSOL + s.realSol) s.reserve < s.reserve := buyOut_lt (vx_pos _) h.reserve_pos

theorem k_buy {s : St} (h : Inv s) (n : Nat) :
    VSOL * SUPPLY ≤ (VSOL + (s.realSol + n)) * (s.reserve - buyOut n (VSOL + s.realSol) s.reserve) := by
  have := buy_k (n := n) (y := s.reserve) (vx_pos s.realSol)
  rw [← Nat.add_assoc]
  exact Nat.le_trans h.k this

theorem k_sell {s : St} (h : Inv s) {t : Nat} (ht : 0 < t) (hc : t ≤ s.circ) :
    VSOL * SUPPLY ≤ (VSOL + (s.realSol - sellOut t (VSOL + s.realSol) s.reserve)) * (s.reserve + t) := by
  have hg := h.sell_covered ht hc
  have := sell_k (t := t) (x := VSOL + s.realSol) (y := s.reserve)
  have e : VSOL + (s.realSol - sellOut t (VSOL + s.realSol) s.reserve)
      = VSOL + s.realSol - sellOut t (VSOL + s.realSol) s.reserve := by omega
  rw [e]
  exact Nat.le_trans h.k this

theorem rinv_join {c : R} {pre post : List Pos} {p : Pos} (n t m : Nat) (hp : c.ps = pre ++ p :: post)
    (h : RInv c 0) : RInv (c.join pre post p n t m) 0 := by
  have h1 := touch_inv n t hp h
  have h2 := reweigh_inv (p := ⟨n, c.rpt, (settlePos c.rpt p).owed - forfeit c p t⟩) m
    (c := touch c pre post p n t) (pre := pre) (post := post) rfl rfl h1
  exact distribute_inv h2

theorem rinv_touched {c : R} {pre post : List Pos} {p : Pos} (n t tip : Nat) (hp : c.ps = pre ++ p :: post)
    (ht : tip ≤ forfeit c p t) (h : RInv c 0) : RInv (c.touched pre post p n t tip) tip := by
  have h1 := touch_inv n t hp h
  apply distribute_inv
  have e : tip + (forfeit c p t - tip) = 0 + forfeit c p t := by omega
  rw [e]; exact h1

theorem join_pot (c : R) (pre post : List Pos) (p : Pos) (n t m : Nat) :
    (c.join pre post p n t m).pot = c.pot := by simp [R.join, distribute_pot, reweigh, touch]
theorem touched_pot (c : R) (pre post : List Pos) (p : Pos) (n t tip : Nat) :
    (c.touched pre post p n t tip).pot = c.pot := by simp [R.touched, distribute_pot, touch]

theorem bought_owes (s : St) (solIn : Nat) (q : Buy)
    (hp : q.fees.platform + q.fees.keeper + q.fees.creator + q.fees.pot = q.fees.total) :
    (s.bought solIn q).owes = s.owes + q.net + q.fees.total + q.openFee := by
  unfold St.bought St.accrue St.owes
  simp only [addToPot_pot]
  cases s.creatorOut <;> simp <;> omega

theorem sold_owes (s : St) (t k : Nat) (q : Sell) (c : R) (hc : c.pot = s.r.pot) (hg : q.gross ≤ s.realSol)
    (hp : q.fees.platform + q.fees.keeper + q.fees.creator + q.fees.pot = q.fees.total) :
    (s.sold t k q c).owes + q.gross = s.owes + q.fees.total + k := by
  unfold St.sold St.accrue St.owes Fees.withMark
  simp only [addToPot_pot, hc]
  cases s.creatorOut <;> simp <;> omega

theorem inv_step {s s' : St} (st : Step s s') (h : Inv s) : Inv s' := by
  have hsol := h.sol
  have hsup := h.supply
  have hvault := h.vault
  unfold St.owes at hsol
  cases st with
  | gift n =>
    refine inv_of h ?_ hvault hsup h.k h.rewards rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    simp only [St.owes]; omega
  | giftTokens t ht =>
    refine inv_of h ?_ ?_ ?_ h.k h.rewards rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    · simp only [St.owes]; omega
    · simp only; omega
    · simp only; omega
  | burnOwn t ht =>
    refine inv_of h ?_ hvault ?_ h.k h.rewards rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    · simp only [St.owes]; omega
    · simp only; omega
  | openPos =>
    refine inv_of h ?_ hvault hsup h.k ?_ rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    · simp only [St.owes]; omega
    · have hr := h.rewards
      refine ⟨?_, ?_, ?_⟩
      · simp only [patients_cons, Nat.zero_add]; exact hr.elig
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Nat.zero_le _
        · exact hr.debt q hq
      · simp only [dues_cons, due, Nat.zero_mul, Nat.zero_add]; have := hr.solvent; omega
  | closePos pre post d hp =>
    refine inv_of h ?_ hvault hsup h.k ?_ rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    · simp only [St.owes]; omega
    · have hr := h.rewards
      have he := hr.elig
      have hs := hr.solvent
      have hd := hr.debt
      rw [hp, patients_append, patients_cons] at he
      rw [hp, dues_append, dues_cons] at hs
      rw [hp] at hd
      refine ⟨?_, ?_, ?_⟩
      · simp only [patients_append]; simpa using he
      · intro q hq
        simp only [List.mem_append] at hq
        exact hd q (by simp only [List.mem_append, List.mem_cons]; rcases hq with hq | hq <;> simp [hq])
      · simp only [dues_append]; simp only [due] at hs; omega
  | reopenPos pre post d hp =>
    refine inv_of h ?_ hvault hsup h.k ?_ rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    · simp only [St.owes]; omega
    · have hr := h.rewards
      have he := hr.elig
      have hs := hr.solvent
      have hd := hr.debt
      rw [hp, patients_append, patients_cons] at he
      rw [hp, dues_append, dues_cons] at hs
      rw [hp] at hd
      refine ⟨?_, ?_, ?_⟩
      · simp only [patients_append, patients_cons]; exact he
      · intro q hq
        simp only [List.mem_append, List.mem_cons] at hq
        rcases hq with hq | rfl | hq
        · exact hd q (by simp [hq])
        · exact Nat.zero_le _
        · exact hd q (by simp [hq])
      · simp only [dues_append, dues_cons]; simp only [due, Nat.zero_mul] at *; omega
  | bid a hs =>
    have hh := h.hatching hs
    refine ⟨?_, hvault, hsup, h.k, h.rewards, ?_, ?_, ?_, ?_⟩
    · simp only [St.owes]; omega
    · intro _
      refine ⟨hh.1, hh.2.1, hh.2.2.1, by simp only; omega, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨rfl, rfl⟩
        · exact hh.2.2.2.2.2 b hb
    all_goals (intro hset; simp only at hset; rw [hs] at hset; cases hset)
  | raise a pre post b hs hb =>
    have hh := h.hatching hs
    refine ⟨?_, hvault, hsup, h.k, h.rewards, ?_, ?_, ?_, ?_⟩
    · simp only [St.owes]; omega
    · intro _
      refine ⟨hh.1, hh.2.1, hh.2.2.1, by simp only; omega, ?_, ?_⟩
      · have hsum := hh.2.2.2.2.1
        rw [hb, sum_split] at hsum
        simp only [sum_split]; omega
      · intro c hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hc | rfl | hc
        · exact hh.2.2.2.2.2 c (by rw [hb]; simp [hc])
        · exact hh.2.2.2.2.2 b (by rw [hb]; simp)
        · exact hh.2.2.2.2.2 c (by rw [hb]; simp [hc])
    all_goals (intro hset; simp only at hset; rw [hs] at hset; cases hset)
  | settle isqrt o hs ho =>
    obtain ⟨hres, hreal, htok, hleft, hsum, hbids⟩ := h.hatching hs
    obtain ⟨o', ho', hq, hu, hsplit, hk⟩ := settle_total isqrt s.hatchSol
    rw [ho] at ho'; cases ho'
    have hlt := hatch_lt
    refine ⟨?_, ?_, ?_, ?_, addToPot_inv _ h.rewards, ?_, ?_, ?_, ?_⟩
    · simp only [St.owes, addToPot_pot]; omega
    · simp only; omega
    · simp only; omega
    · simp only [hres, hreal, Nat.zero_add]; exact hk
    · intro hset; cases hset
    · intro _
      have e : (s.bids.map fun b => if b.refunded then 0 else (hatchShare b.amount s.hatchSol o.solUsed o.tokens).2)
          = (s.bids.map Bid.amount).map fun a => (hatchShare a s.hatchSol o.solUsed o.tokens).2 := by
        rw [List.map_map]
        apply List.map_congr_left
        intro b hb
        simp [(hbids b hb).2]
      have := refunds_list (s.bids.map Bid.amount) s.hatchSol o.solUsed hsum hu o.tokens
      show (s.bids.map fun b => if b.refunded then 0 else (hatchShare b.amount s.hatchSol o.solUsed o.tokens).2).sum ≤ s.solLeft - o.solUsed
      rw [e]; omega
    · intro _
      have e : (s.bids.map fun b => (hatchShare b.amount s.hatchSol o.solUsed o.tokens).1 - b.claimed)
          = (s.bids.map Bid.amount).map fun a => (hatchShare a s.hatchSol o.solUsed o.tokens).1 := by
        rw [List.map_map]
        apply List.map_congr_left
        intro b hb
        simp [(hbids b hb).1]
      have := shares_list (s.bids.map Bid.amount) s.hatchSol o.solUsed hsum o.tokens
      show (s.bids.map fun b => (hatchShare b.amount s.hatchSol o.solUsed o.tokens).1 - b.claimed).sum ≤ o.tokens
      rw [e]; exact this
    · intro _ b hb
      simp only at hb
      rw [(hbids b hb).1]; exact Nat.zero_le _
  | claim pre post b e pays hs hb =>
    have hrf := refund_in_full h hs hb
    have hsd := send_in_full h hs hb e
    have hrl := refundDue_le h hs hb
    have htl := tokensDue_le h hs hb
    have hv := vested_le (s.share b) e
    have hpd := h.paid hs b (by rw [hb]; simp)
    have hsend : s.sendNow b e ≤ s.tokensDue b := by rw [hsd]; unfold St.tokensDue; omega
    have hpay : (if pays = true then s.refundNow b else 0) ≤ s.refundDue b := by
      rw [hrf]; cases pays <;> simp
    generalize hP : (if pays = true then s.refundNow b else 0) = P at *
    generalize hS : s.sendNow b e = S at *
    refine ⟨?_, ?_, ?_, h.k, h.rewards, ?_, ?_, ?_, ?_⟩
    · simp only [St.owes]; omega
    · simp only; omega
    · simp only; omega
    · intro hset; simp only at hset; rw [hs] at hset; cases hset
    · intro _
      have hr := h.refunds hs
      rw [hb, sum_split] at hr
      have key : ∀ c : Bid, (St.refundDue { s with
          lamports := s.lamports - P, solLeft := s.solLeft - P, vault := s.vault - S, circ := s.circ + S,
          tokLeft := s.tokLeft - S,
          bids := pre ++ ⟨b.amount, b.claimed + S, b.refunded || pays⟩ :: post } c) = s.refundDue c := fun _ => rfl
      simp only [sum_split]
      have kb : s.refundDue ⟨b.amount, b.claimed + S, b.refunded || pays⟩ + P ≤ s.refundDue b := by
        rw [← hP, hrf]
        unfold St.refundDue St.refund
        cases hbr : b.refunded <;> cases pays <;> simp
      have e1 := List.map_congr_left (l := pre) fun c _ => key c
      have e2 := List.map_congr_left (l := post) fun c _ => key c
      rw [e1, e2, key]
      omega
    · intro _
      have hr := h.tokens hs
      rw [hb, sum_split] at hr
      have key : ∀ c : Bid, (St.tokensDue { s with
          lamports := s.lamports - P, solLeft := s.solLeft - P, vault := s.vault - S, circ := s.circ + S,
          tokLeft := s.tokLeft - S,
          bids := pre ++ ⟨b.amount, b.claimed + S, b.refunded || pays⟩ :: post } c) = s.tokensDue c := fun _ => rfl
      simp only [sum_split]
      have kb : s.tokensDue ⟨b.amount, b.claimed + S, b.refunded || pays⟩ + S = s.tokensDue b := by
        have e0 : s.share ⟨b.amount, b.claimed + S, b.refunded || pays⟩ = s.share b := rfl
        unfold St.tokensDue at *
        rw [e0]
        simp only
        omega
      have e1 := List.map_congr_left (l := pre) fun c _ => key c
      have e2 := List.map_congr_left (l := post) fun c _ => key c
      rw [e1, e2, key]
      omega
    · intro _ c hc
      simp only [List.mem_append, List.mem_cons] at hc
      have keyS : ∀ c : Bid, (St.share { s with
          lamports := s.lamports - P, solLeft := s.solLeft - P, vault := s.vault - S, circ := s.circ + S,
          tokLeft := s.tokLeft - S,
          bids := pre ++ ⟨b.amount, b.claimed + S, b.refunded || pays⟩ :: post } c) = s.share c := fun _ => rfl
      rw [keyS]
      rcases hc with hc | rfl | hc
      · exact h.paid hs c (by rw [hb]; simp [hc])
      · have e0 : s.share ⟨b.amount, b.claimed + S, b.refunded || pays⟩ = s.share b := rfl
        rw [e0]; simp only; unfold St.tokensDue at hsend; omega
      · exact h.paid hs c (by rw [hb]; simp [hc])
  | closeBid pre post b hs hb hd hr hlast =>
    refine ⟨hsol, hvault, hsup, h.k, h.rewards, ?_, ?_, ?_, ?_⟩
    · intro hset; simp only at hset; rw [hs] at hset; cases hset
    · intro _
      have hr := h.refunds hs
      rw [hb, sum_split] at hr
      simp only [List.map_append, List.sum_append]
      exact Nat.le_trans (by exact Nat.le_refl _) (show _ from by
        have : (pre.map s.refundDue).sum + (post.map s.refundDue).sum ≤ s.solLeft := by omega
        exact this)
    · intro _
      have hr := h.tokens hs
      rw [hb, sum_split] at hr
      simp only [List.map_append, List.sum_append]
      exact (show (pre.map s.tokensDue).sum + (post.map s.tokensDue).sum ≤ s.tokLeft by omega)
    · intro _ c hc
      simp only [List.mem_append] at hc
      exact h.paid hs c (by rw [hb]; simp only [List.mem_append, List.mem_cons]; rcases hc with hc | hc <;> simp [hc])
  | closeLast b hs hb hd hr =>
    refine ⟨?_, ?_, ?_, ?_, addToPot_inv _ h.rewards, ?_, ?_, ?_, ?_⟩
    · simp only [St.dust, St.owes, addToPot_pot]; omega
    · simp only [St.dust]; omega
    · simp only [St.dust]; omega
    · simp only [St.dust]
      exact Nat.le_trans h.k (Nat.mul_le_mul_left _ (by omega))
    · intro hset; simp only [St.dust] at hset; rw [hs] at hset; cases hset
    · intro _; simp [St.dust]
    · intro _; simp [St.dust]
    · intro _ c hc; simp [St.dust] at hc
  | joinPos pre post p n t m hp =>
    refine inv_of h ?_ hvault hsup h.k (rinv_join n t m hp h.rewards) rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    simp only [St.owes, join_pot]; omega
  | buy solIn o rt q pre post p n t hs hq hp =>
    obtain ⟨hcons, hparts, hout, _⟩ := buy_conserves hq
    have hlt := buy_tokens h q.net
    rw [← hout] at hlt
    have hk := k_buy h q.net
    rw [← hout] at hk
    have ho := bought_owes s solIn q hparts
    have hr : RInv (s.bought solIn q).r 0 := addToPot_inv _ (addToPot_inv _ h.rewards)
    have hps : (s.bought solIn q).r.ps = pre ++ p :: post := by
      simp only [St.bought, St.accrue, addToPot_ps]; exact hp
    refine inv_of h ?_ ?_ ?_ hk (rinv_touched n t 0 hps (Nat.zero_le _) hr) rfl rfl rfl rfl rfl rfl rfl
      (fun hf => by rw [hs] at hf; cases hf)
    · have e : St.owes { s.bought solIn q with r := (s.bought solIn q).r.touched pre post p n t 0 }
          = (s.bought solIn q).owes := by simp only [St.owes, touched_pot]
      rw [e, ho]
      simp only [St.owes, St.bought, St.accrue]; omega
    · simp only [St.bought, St.accrue]; omega
    · simp only [St.bought, St.accrue]; omega
  | sell t k rt parts q pre post p n u m isC hs ht0 htc hq hk hp =>
    obtain ⟨hg, hcons, hparts⟩ := sell_conserves hq
    have hcov := h.sell_covered ht0 htc
    rw [← hg] at hcov
    have hkk := k_sell h ht0 htc
    rw [← hg] at hkk
    have hrj := rinv_join n u m hp h.rewards
    have hpot := join_pot s.r pre post p n u m
    generalize s.r.join pre post p n u m = c at *
    have ho := sold_owes s t k q c hpot hcov hparts
    have i1 : Inv (s.sold t k q c) := by
      refine inv_of h ?_ ?_ ?_ hkk (addToPot_inv _ hrj) rfl rfl rfl rfl rfl rfl rfl
        (fun hf => by rw [hs] at hf; cases hf)
      · have e : (s.sold t k q c).lamports = s.lamports - (q.solOut - k) := rfl
        rw [e]
        simp only [St.owes] at ho ⊢
        omega
      · simp only [St.sold, St.accrue]; omega
      · simp only [St.sold, St.accrue]; omega
    cases isC with
    | false => exact i1
    | true =>
      have i1s := i1.sol
      refine inv_of i1 ?_ i1.vault i1.supply i1.k (addToPot_inv _ i1.rewards) rfl rfl rfl rfl rfl rfl rfl
        (fun _ => ⟨rfl, rfl⟩)
      show (s.sold t k q c).forfeitCreator.owes ≤ (s.sold t k q c).lamports
      rw [forfeitCreator_owes]
      exact i1s
  | collect a b ha hb =>
    refine inv_of h ?_ hvault hsup h.k h.rewards rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    simp only [St.owes]; omega
  | claimCreator a ha =>
    refine inv_of h ?_ hvault hsup h.k h.rewards rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    simp only [St.owes]; omega
  | claimRewards pre post p n t hp =>
    have h1 := rinv_touched n t 0 hp (Nat.zero_le _) h.rewards
    have hpot := touched_pot s.r pre post p n t 0
    have hps : (s.r.touched pre post p n t 0).ps = pre ++ ⟨n, s.r.rpt, s.r.paysOut p t⟩ :: post := by
      simp only [R.touched, distribute_ps]; rfl
    generalize s.r.touched pre post p n t 0 = c at *
    generalize s.r.paysOut p t = owed at *
    have hle := owed_le_claimable (p := ⟨n, s.r.rpt, owed⟩) (by rw [hps]; simp) h1
    simp only at hle
    refine inv_of h ?_ hvault hsup h.k ?_ rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    · simp only [St.owes]; omega
    · have he := h1.elig
      have hd := h1.debt
      have hsv := h1.solvent
      rw [hps, patients_append, patients_cons] at he
      rw [hps] at hd
      rw [hps, dues_append, dues_cons] at hsv
      refine ⟨?_, ?_, ?_⟩
      · simp only [patients_append, patients_cons]; exact he
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact hd x (by simp [hx])
        · exact hd ⟨n, s.r.rpt, owed⟩ (by simp)
        · exact hd x (by simp [hx])
      · simp only [dues_append, dues_cons, Nat.sub_mul]
        simp only [due] at *
        rw [hpot] at hsv
        simp only [Nat.zero_mul, Nat.zero_add] at *
        omega
  | sync pre post p n t own hp =>
    have htip : s.r.tip p t own ≤ forfeit s.r p t := by
      unfold R.tip
      generalize forfeit s.r p t = f
      split
      · omega
      · simp only [SYNC_TIP_BPS, BPS]; omega
    have h2 := rinv_touched n t _ hp htip h.rewards
    have hpot := touched_pot s.r pre post p n t (s.r.tip p t own)
    generalize s.r.tip p t own = tip at *
    have hb := h2.buyback_le
    have h3 : RInv { s.r.touched pre post p n t tip with pot := (s.r.touched pre post p n t tip).pot - tip } 0 :=
      rinv_pay (by simpa using h2)
    rw [hpot] at h3
    refine inv_of h ?_ hvault hsup h.k h3 rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩)
    simp only [St.owes]; omega
  | buyback chunk hs hc =>
    have htip := (buyback_tip chunk).2
    have hlt : s.burns chunk < s.reserve := buy_tokens h (chunk - buybackTip chunk)
    have hk : VSOL * SUPPLY ≤ (VSOL + (s.realSol + (chunk - buybackTip chunk))) * (s.reserve - s.burns chunk) :=
      k_buy h (chunk - buybackTip chunk)
    have hbp := h.rewards.buyback_le
    generalize buybackTip chunk = tip at *
    generalize s.burns chunk = out at *
    refine inv_of h ?_ ?_ ?_ hk ?_ rfl rfl rfl rfl rfl rfl rfl (fun hf => by rw [hs] at hf; cases hf)
    · simp only [St.owes]; omega
    · simp only; omega
    · simp only; omega
    · have hr := h.rewards
      refine ⟨hr.elig, hr.debt, ?_⟩
      have := hr.solvent
      simp only [Nat.sub_mul]
      have := Nat.mul_le_mul_right SCALE hc
      omega

theorem inv_reachable {s : St} (h : Steps St.launch s) : Inv s := by
  induction h with
  | refl => exact inv_launch
  | tail _ st ih => exact inv_step st ih

/-! ### What that means, for any state any history can reach -/

/-- The coin account always holds everything it owes: the curve's SOL, every fee, the pot, every refund. -/
theorem always_solvent {s : St} (h : Steps St.launch s) : s.owes ≤ s.lamports := (inv_reachable h).sol

/-- Every token in anyone's wallet can be sold, all together or in any part: the SOL is there. -/
theorem every_sell_covered {s : St} (h : Steps St.launch s) {t : Nat} (ht : 0 < t) (hc : t ≤ s.circ) :
    sellOut t (VSOL + s.realSol) s.reserve ≤ s.realSol ∧ s.realSol ≤ s.lamports := by
  have i := inv_reachable h
  refine ⟨i.sell_covered ht hc, ?_⟩
  have := i.sol
  unfold St.owes at this
  omega

/-- What every holder is owed, booked or not, is in the pot beside the buyback's share, and in the account. -/
theorem every_claim_covered {s : St} (h : Steps St.launch s) :
    (s.r.ps.map fun p => (settlePos s.r.rpt p).owed).sum + s.r.buyback ≤ s.r.pot ∧ s.r.pot ≤ s.lamports := by
  have i := inv_reachable h
  refine ⟨all_owed_le_claimable i.rewards, ?_⟩
  have := i.sol
  unfold St.owes at this
  omega

/-- Every refund and every token a bidder is still due is there, whoever claims first. -/
theorem every_bidder_covered {s : St} (h : Steps St.launch s) (hs : s.settled = true) :
    (s.bids.map s.refundDue).sum ≤ s.solLeft ∧ s.solLeft ≤ s.lamports
      ∧ (s.bids.map s.tokensDue).sum ≤ s.tokLeft ∧ s.tokLeft ≤ s.vault := by
  have i := inv_reachable h
  have h1 := i.sol
  have h2 := i.vault
  unfold St.owes at h1
  exact ⟨i.refunds hs, by omega, i.tokens hs, by omega⟩

/-- A Hatch can always be settled. -/
theorem always_settles {s : St} (isqrt : Nat → Nat) : ∃ o, settleHatch isqrt s.hatchSol = some o :=
  (settle_total isqrt s.hatchSol).imp fun _ h => h.1

/-- The price only rises above the opening one by SOL that came in: k is never below the opening k. -/
theorem k_never_falls {s : St} (h : Steps St.launch s) : VSOL * SUPPLY ≤ (VSOL + s.realSol) * s.reserve :=
  (inv_reachable h).k

end Lasthand
