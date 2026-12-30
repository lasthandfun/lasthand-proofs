/-
The launch guard (trade.rs `process_buy`, `guard_on`, `guard_record`, `process_close_guard`; note 04): for at least
OPEN_SECS after trading opens, then until GUARD_BUYS counted buys or GUARD_MAX_SECS, a wallet can't buy more than 2% of
the supply in all.

The model keeps what the program keeps (the coin's counter and slot, each wallet's record) and, as ghosts, every buy
made while the guard was on and the wallets that counted. `formal/diff guard` plays the real .so's buys and closes, and
`Check.lean` runs them through these functions: the same accepted, the same refused, the same records.

What's not here: which wallet signs (wallets are numbers; that a record is the signer's own is its PDA, an account
check), the price (any `tokens` the curve gives), and Hatch tokens (they have their own 1.5% cap, `Fair.lean`, and
don't count here: a Hatch bidder can hold up to 1.5% from the Hatch plus 2% bought while the guard is on).
-/
import Lasthand.Math
namespace Lasthand

def GUARD_BUYS : Nat := 20
def GUARD_MAX_SECS : Nat := 300
def GUARD_MAX_TOKENS : Nat := SUPPLY / 50

/-- trade.rs `guard_on`, `since` the seconds since trading opened. -/
def guardOn (buys since : Nat) : Bool := since < OPEN_SECS || (buys < GUARD_BUYS && since < GUARD_MAX_SECS)

structure GRec where
  bought : Nat := 0
  counted : Bool := false
  /-- the account exists -/
  live : Bool := false
deriving Repr, DecidableEq

structure G where
  buys : Nat
  slot : Nat
  /-- when the last instruction ran, in seconds since trading opened -/
  since : Nat
  recs : Nat → GRec
  /-- ghost: (wallet, tokens) of every buy while the guard was on -/
  log : List (Nat × Nat)
  /-- ghost: the wallets that counted -/
  counted : List Nat

/-- launch.rs: no counted buys; `guard_slot` is whatever the program starts it at. -/
def G.start (slot : Nat) : G := ⟨0, slot, 0, fun _ => {}, [], []⟩

def G.set (g : G) (w : Nat) (r : GRec) : Nat → GRec := fun v => if v = w then r else g.recs v

/-- trade.rs `process_buy`, its guard part: wallet `w` pays `sol` for `tokens` at `since`, in `slot`. `none`: refused.
Time only moves forward (the model's assumption, not a check of the program's). -/
def G.buy (g : G) (w sol tokens since slot : Nat) : Option G :=
  if since < g.since then none
  else if guardOn g.buys since then
    let r := g.recs w
    if r.bought + tokens ≤ GUARD_MAX_TOKENS then
      let counts := decide (g.buys < GUARD_BUYS) && decide (MIN_BID ≤ sol) && decide (slot ≠ g.slot) && !r.counted
      some { buys := if counts then g.buys + 1 else g.buys
             slot := if counts then slot else g.slot
             since
             recs := g.set w ⟨r.bought + tokens, r.counted || counts, true⟩
             log := (w, tokens) :: g.log
             counted := if counts then w :: g.counted else g.counted }
    else none
  else some { g with since }

/-- trade.rs `process_close_guard`: anyone, once the guard is over, closes a wallet's record. -/
def G.close (g : G) (w since : Nat) : Option G :=
  if since < g.since then none
  else if (g.recs w).live && !guardOn g.buys since then some { g with since, recs := g.set w {} } else none

inductive GReach : G → Prop
  | start (slot : Nat) : GReach (G.start slot)
  | buy {g g' : G} {w sol tokens since slot : Nat} : GReach g → g.buy w sol tokens since slot = some g' → GReach g'
  | close {g g' : G} {w since : Nat} : GReach g → g.close w since = some g' → GReach g'

/-- What a wallet bought while the guard was on, from the ghost log. -/
def boughtIn (l : List (Nat × Nat)) (w : Nat) : Nat := ((l.filter fun e => e.1 = w).map Prod.snd).sum
def G.boughtBy (g : G) (w : Nat) : Nat := boughtIn g.log w

/-! ### When it's on -/

/-- On for at least the first 30 s, whatever happens. -/
theorem guard_first_30s {buys since : Nat} (h : since < OPEN_SECS) : guardOn buys since = true := by
  simp [guardOn, h]

/-- Over by 300 s, whatever happens. -/
theorem guard_over_by_300s {buys since : Nat} (h : guardOn buys since = true) : since < GUARD_MAX_SECS := by
  simp only [guardOn, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  simp only [OPEN_SECS, GUARD_MAX_SECS] at *
  omega

/-- Before 300 s it ends only on its 20th counted buy. -/
theorem guard_early_end {buys since : Nat} (h : guardOn buys since = false) (hs : since < GUARD_MAX_SECS) :
    GUARD_BUYS ≤ buys := by
  simp only [guardOn, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff] at h
  omega

/-- Once off, never on again: neither time nor the counter goes back. -/
theorem guard_stays_off {b b' s s' : Nat} (h : guardOn b s = false) (hb : b ≤ b') (hs : s ≤ s') :
    guardOn b' s' = false := by
  simp only [guardOn, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff] at *
  omega

/-! ### What holds in every state -/

structure GInv (g : G) : Prop where
  /-- while the guard is on, each record is what its wallet has bought -/
  records : guardOn g.buys g.since = true → ∀ w, (g.recs w).bought = g.boughtBy w
  /-- the 2% cap -/
  cap : ∀ w, g.boughtBy w ≤ GUARD_MAX_TOKENS
  /-- each counted buy is a different wallet's -/
  nodup : g.counted.Nodup
  len : g.counted.length = g.buys
  most : g.buys ≤ GUARD_BUYS
  /-- while it's on, a wallet that counted has it on its record -/
  marks : guardOn g.buys g.since = true → ∀ w ∈ g.counted, (g.recs w).counted = true

theorem boughtIn_cons (l : List (Nat × Nat)) (w v t : Nat) :
    boughtIn ((v, t) :: l) w = (if v = w then t else 0) + boughtIn l w := by
  by_cases h : v = w <;> simp [boughtIn, h]

theorem ginv_start (slot : Nat) : GInv (G.start slot) := by
  refine ⟨?_, ?_, List.nodup_nil, rfl, Nat.zero_le _, ?_⟩
  · intro _ w; rfl
  · intro w; simp [G.boughtBy, G.start, boughtIn]
  · intro _ w hw; simp [G.start] at hw

/-- On now means on at any earlier time with the same count. -/
theorem guard_on_before {b s s' : Nat} (h : guardOn b s' = true) (hs : s ≤ s') : guardOn b s = true := by
  cases e : guardOn b s
  · have := guard_stays_off e (Nat.le_refl b) hs; rw [this] at h; cases h
  · rfl

theorem ginv_buy {g g' : G} {w sol tokens since slot : Nat} (i : GInv g) (h : g.buy w sol tokens since slot = some g') :
    GInv g' := by
  unfold G.buy at h
  dsimp only at h
  split at h
  · cases h
  rename_i hlt
  split at h
  · rename_i hon
    have hon0 := guard_on_before hon (Nat.le_of_not_lt hlt)
    have hrec := i.records hon0
    split at h
    · rename_i hcap
      cases h
      generalize hc : (decide (g.buys < GUARD_BUYS) && decide (MIN_BID ≤ sol) && decide (slot ≠ g.slot)
        && !(g.recs w).counted) = counts
      have hbB : ∀ v, boughtIn ((w, tokens) :: g.log) v = (if w = v then tokens else 0) + g.boughtBy v :=
        fun v => boughtIn_cons g.log v w tokens
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ v
        show _ = boughtIn ((w, tokens) :: g.log) v
        rw [hbB v]
        simp only [G.set]
        by_cases e : v = w
        · subst e; simp [hrec v]; omega
        · simp [e, Ne.symm e, hrec v]
      · intro v
        show boughtIn ((w, tokens) :: g.log) v ≤ _
        rw [hbB v]
        by_cases e : w = v
        · subst e; simp only [ite_true]; rw [← hrec w]; omega
        · simp only [e, ite_false, Nat.zero_add]; exact i.cap v
      · cases counts
        · exact i.nodup
        · simp only [ite_true, List.nodup_cons]
          refine ⟨fun hw => ?_, i.nodup⟩
          have := i.marks hon0 w hw
          simp [this] at hc
      · cases counts <;> simp [i.len]
      · cases counts
        · exact i.most
        · simp only [ite_true]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.1.1.1
      · intro _ v hv
        simp only [G.set]
        by_cases e : v = w
        · subst e
          cases counts
          · simp only [Bool.or_false]; exact i.marks hon0 v hv
          · simp
        · simp only [e, ite_false]
          cases counts
          · exact i.marks hon0 v hv
          · simp only [ite_true, List.mem_cons] at hv
            rcases hv with rfl | hv
            · exact absurd rfl e
            · exact i.marks hon0 v hv
    · cases h
  · rename_i hoff
    cases h
    have hoff' : guardOn g.buys since = false := by simpa using hoff
    exact ⟨fun hon => (by rw [hoff'] at hon; cases hon), i.cap, i.nodup, i.len, i.most,
      fun hon => (by rw [hoff'] at hon; cases hon)⟩

theorem ginv_close {g g' : G} {w since : Nat} (i : GInv g) (h : g.close w since = some g') : GInv g' := by
  unfold G.close at h
  split at h
  · cases h
  split at h
  · rename_i _ hc
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨fun hon => (by rw [hc.2] at hon; cases hon), i.cap, i.nodup, i.len, i.most,
      fun hon => (by rw [hc.2] at hon; cases hon)⟩
  · cases h

theorem ginv_reach {g : G} (h : GReach g) : GInv g := by
  induction h with
  | start slot => exact ginv_start slot
  | buy _ hb ih => exact ginv_buy ih hb
  | close _ hc ih => exact ginv_close ih hc

/-- No wallet buys more than 2% of the supply while the guard is on, however it splits its buys, and whether or not it
moves tokens out between them. -/
theorem guard_cap {g : G} (h : GReach g) (w : Nat) : g.boughtBy w ≤ GUARD_MAX_TOKENS := (ginv_reach h).cap w

/-- One wallet counts once, so ending the guard early takes 20 different wallets. -/
theorem guard_wallets {g : G} (h : GReach g) : g.counted.Nodup ∧ g.counted.length = g.buys ∧ g.buys ≤ GUARD_BUYS :=
  have i := ginv_reach h; ⟨i.nodup, i.len, i.most⟩

/-- Every buy the guard lets through keeps its wallet within 2%; any buy that would pass it is refused. -/
theorem guard_refuses {g : G} (h : GReach g) {w sol tokens since slot : Nat} (hs : g.since ≤ since)
    (hon : guardOn g.buys since = true) (hover : GUARD_MAX_TOKENS < g.boughtBy w + tokens) :
    g.buy w sol tokens since slot = none := by
  have i := ginv_reach h
  have hon0 := guard_on_before hon hs
  have h1 : ¬since < g.since := by omega
  have h3 : ¬(g.recs w).bought + tokens ≤ GUARD_MAX_TOKENS := by rw [i.records hon0 w]; omega
  simp [G.buy, h1, hon, h3]

end Lasthand
