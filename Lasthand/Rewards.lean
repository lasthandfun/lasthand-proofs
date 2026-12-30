/- The holder rewards: what every position is owed, booked or not, never passes what the pot holds for them. -/
import Lasthand.Arith
namespace Lasthand

/-- The part of a position that rewards depend on. -/
structure Pos where
  patient : Nat
  debt : Nat
  owed : Nat
deriving Repr, DecidableEq

/-- The part of a coin that rewards depend on, with every position on it. -/
structure R where
  pot : Nat
  buyback : Nat
  elig : Nat
  rpt : Nat
  ps : List Pos
deriving Repr

/-! ### rewards.rs -/
def distribute (c : R) (a : Nat) : R :=
  if c.elig = 0 then { c with buyback := c.buyback + a } else { c with rpt := c.rpt + a * SCALE / c.elig }

def addToPot (c : R) (a : Nat) : R :=
  distribute { c with pot := c.pot + a, buyback := c.buyback + buybackShare a } (a - buybackShare a)

def settlePos (rpt : Nat) (p : Pos) : Pos :=
  ⟨p.patient, rpt, p.owed + p.patient * (rpt - p.debt) / SCALE⟩

/-- What a `touch` forfeits: `t` of the position's patient tokens left the wallet. -/
def forfeit (c : R) (p : Pos) (t : Nat) : Nat :=
  forfeitShare (settlePos c.rpt p).owed (min t p.patient) p.patient

/-- positions.rs `touch`: settle, roll and trim, forfeit, reweigh. `refresh` may leave any number `n` of patient tokens
and have trimmed any number `t`: the theorems hold for all of them. -/
def touch (c : R) (pre post : List Pos) (p : Pos) (n t : Nat) : R :=
  { c with
    elig := c.elig - p.patient + n
    ps := pre ++ ⟨n, c.rpt, (settlePos c.rpt p).owed - forfeit c p t⟩ :: post }

/-- A settled position's patient tokens become `n` (a sell, a late Hatch claim), and the coin is reweighed. -/
def reweigh (c : R) (pre post : List Pos) (p : Pos) (n : Nat) : R :=
  { c with elig := c.elig - p.patient + n, ps := pre ++ { p with patient := n } :: post }

/-! ### What is owed -/

/-- Booked and unbooked, × SCALE. -/
def due (rpt : Nat) (p : Pos) : Nat := p.owed * SCALE + p.patient * (rpt - p.debt)
def dues (rpt : Nat) (ps : List Pos) : Nat := (ps.map (due rpt)).sum
def patients (ps : List Pos) : Nat := (ps.map Pos.patient).sum

/-- `pend`: lamports forfeited in this instruction and not spread yet. -/
structure RInv (c : R) (pend : Nat) : Prop where
  elig : c.elig = patients c.ps
  debt : ∀ p ∈ c.ps, p.debt ≤ c.rpt
  solvent : dues c.rpt c.ps + pend * SCALE + c.buyback * SCALE ≤ c.pot * SCALE

theorem dues_append (r : Nat) (a b : List Pos) : dues r (a ++ b) = dues r a + dues r b := by
  simp [dues, List.map_append, List.sum_append]
theorem dues_cons (r : Nat) (p : Pos) (b : List Pos) : dues r (p :: b) = due r p + dues r b := by
  simp [dues]
theorem patients_append (a b : List Pos) : patients (a ++ b) = patients a + patients b := by
  simp [patients, List.map_append, List.sum_append]
theorem patients_cons (p : Pos) (b : List Pos) : patients (p :: b) = p.patient + patients b := by
  simp [patients]

theorem dues_raise {r : Nat} (d : Nat) {ps : List Pos} (h : ∀ p ∈ ps, p.debt ≤ r) :
    dues (r + d) ps = dues r ps + d * patients ps := by
  induction ps with
  | nil => simp [dues, patients]
  | cons p ps ih =>
    have h1 := ih fun q hq => h q (by simp [hq])
    have h2 : p.debt ≤ r := h p (by simp)
    rw [dues_cons, dues_cons, patients_cons, h1]
    unfold due
    have e : r + d - p.debt = (r - p.debt) + d := by omega
    rw [e, Nat.mul_add, Nat.mul_add, Nat.mul_comm d p.patient]
    omega

theorem scale_pos : 0 < SCALE := by decide

theorem RInv.buyback_le {c : R} {pend : Nat} (h : RInv c pend) : c.buyback + pend ≤ c.pot := by
  have := h.solvent
  apply Nat.le_of_mul_le_mul_right _ scale_pos
  rw [Nat.add_mul]
  omega

/-- Spreading `a` pending lamports owes the holders at most `a` more. -/
theorem distribute_inv {c : R} {pend a : Nat} (h : RInv c (pend + a)) : RInv (distribute c a) pend := by
  have hs := h.solvent
  rw [Nat.add_mul] at hs
  unfold distribute
  split
  · refine ⟨h.elig, h.debt, ?_⟩
    simp only [Nat.add_mul]
    omega
  · rename_i he
    refine ⟨h.elig, fun p hp => Nat.le_trans (h.debt p hp) (Nat.le_add_right ..), ?_⟩
    simp only
    rw [dues_raise _ h.debt, ← h.elig]
    have := div_mul_le' (a * SCALE) c.elig
    omega

theorem buybackShare_le (a : Nat) : buybackShare a ≤ a := by
  unfold buybackShare
  simp only [BUYBACK_SHARE_BPS, BPS]
  omega

/-- Every inflow is owed at most once: a quarter to the buyback, the rest to the holders. -/
theorem addToPot_inv {c : R} {pend : Nat} (a : Nat) (h : RInv c pend) : RInv (addToPot c a) pend := by
  unfold addToPot
  apply distribute_inv
  refine ⟨h.elig, h.debt, ?_⟩
  have hs := h.solvent
  have hb := buybackShare_le a
  have hb' := Nat.mul_le_mul_right SCALE hb
  simp only [Nat.add_mul, Nat.sub_mul]
  omega

theorem addToPot_pot (c : R) (a : Nat) : (addToPot c a).pot = c.pot + a := by
  unfold addToPot distribute; split <;> rfl
theorem distribute_pot (c : R) (a : Nat) : (distribute c a).pot = c.pot := by
  unfold distribute; split <;> rfl
theorem distribute_ps (c : R) (a : Nat) : (distribute c a).ps = c.ps := by
  unfold distribute; split <;> rfl
theorem addToPot_ps (c : R) (a : Nat) : (addToPot c a).ps = c.ps := by
  unfold addToPot; rw [distribute_ps]

theorem forfeitShare_le (o t b : Nat) : forfeitShare o t b ≤ o := by
  unfold forfeitShare
  split
  · omega
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm b o]
    exact Nat.mul_le_mul_left _ (Nat.min_le_right ..)

theorem settle_due {r : Nat} (p : Pos) : (settlePos r p).owed * SCALE ≤ due r p := by
  unfold settlePos due
  have := div_mul_le' (p.patient * (r - p.debt)) SCALE
  simp only [Nat.add_mul]
  omega

theorem forfeit_le (c : R) (p : Pos) (t : Nat) : forfeit c p t ≤ (settlePos c.rpt p).owed := forfeitShare_le ..

/-- Touching a position only ever moves what it's owed to the pending forfeit. -/
theorem touch_inv {c : R} {pend : Nat} {pre post : List Pos} {p : Pos} (n t : Nat)
    (hp : c.ps = pre ++ p :: post) (h : RInv c pend) : RInv (touch c pre post p n t) (pend + forfeit c p t) := by
  have he := h.elig
  have hd := h.debt
  have hs := h.solvent
  rw [hp, patients_append, patients_cons] at he
  rw [hp] at hd
  rw [hp, dues_append, dues_cons] at hs
  have hf := forfeit_le c p t
  have hdue := settle_due (r := c.rpt) p
  refine ⟨?_, ?_, ?_⟩
  · simp only [touch, patients_append, patients_cons]; omega
  · intro q hq
    simp only [touch, List.mem_append, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · exact hd q (by simp [hq])
    · exact Nat.le_refl _
    · exact hd q (by simp [hq])
  · simp only [touch, dues_append, dues_cons]
    have e : due c.rpt ⟨n, c.rpt, (settlePos c.rpt p).owed - forfeit c p t⟩
        = ((settlePos c.rpt p).owed - forfeit c p t) * SCALE := by
      simp [due]
    rw [e, Nat.sub_mul, Nat.add_mul]
    have := Nat.mul_le_mul_right SCALE hf
    omega

/-- Once settled, a position's patient tokens can change without anything new being owed. -/
theorem reweigh_inv {c : R} {pend : Nat} {pre post : List Pos} {p : Pos} (n : Nat)
    (hp : c.ps = pre ++ p :: post) (hset : p.debt = c.rpt) (h : RInv c pend) :
    RInv (reweigh c pre post p n) pend := by
  have he := h.elig
  have hd := h.debt
  have hs := h.solvent
  rw [hp, patients_append, patients_cons] at he
  rw [hp] at hd
  rw [hp, dues_append, dues_cons] at hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [reweigh, patients_append, patients_cons]; omega
  · intro q hq
    simp only [reweigh, List.mem_append, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · exact hd q (by simp [hq])
    · simp only [hset]; exact Nat.le_refl _
    · exact hd q (by simp [hq])
  · simp only [reweigh, dues_append, dues_cons]
    have e : due c.rpt { p with patient := n } = due c.rpt p := by simp [due, hset]
    rw [e]; omega

/-- What one position is owed is in the pot, buyback share aside: a claim is never refused (`PotTooSmall`). -/
theorem owed_le_claimable {c : R} {pend : Nat} {p : Pos} (hp : p ∈ c.ps) (h : RInv c pend) :
    p.owed + pend + c.buyback ≤ c.pot := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem hp
  have hs := h.solvent
  rw [e, dues_append, dues_cons] at hs
  unfold due at hs
  apply Nat.le_of_mul_le_mul_right _ scale_pos
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- And so is what all of them are owed together, booked or not. -/
theorem all_owed_le_claimable {c : R} (h : RInv c 0) :
    (c.ps.map fun p => (settlePos c.rpt p).owed).sum + c.buyback ≤ c.pot := by
  have key : ∀ ps : List Pos, (ps.map fun p => (settlePos c.rpt p).owed).sum * SCALE ≤ dues c.rpt ps := by
    intro ps
    induction ps with
    | nil => simp [dues]
    | cons p ps ih =>
      have := settle_due (r := c.rpt) p
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, dues_cons]
      omega
  have := key c.ps
  have hs := h.solvent
  apply Nat.le_of_mul_le_mul_right _ scale_pos
  rw [Nat.add_mul]
  omega

/-- The settle's product fits: it never passes the pot × SCALE (so 2^64 · 10^18 < 2^124). -/
theorem settle_product {c : R} {pend : Nat} {p : Pos} (hp : p ∈ c.ps) (h : RInv c pend) :
    p.patient * (c.rpt - p.debt) ≤ c.pot * SCALE := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem hp
  have hs := h.solvent
  rw [e, dues_append, dues_cons] at hs
  unfold due at hs
  omega

/-- A holder earns their share by tokens, floored: at most `a·p/elig` lamports of an inflow's `a`, and a newcomer who
settles after it earns none of it. -/
theorem newcomer_earns_nothing (c : R) (n : Nat) : (settlePos c.rpt ⟨n, c.rpt, 0⟩).owed = 0 := by
  simp [settlePos]

theorem earned_share {c : R} (a : Nat) (p : Pos) (hd : p.debt = c.rpt) (he : c.elig ≠ 0) :
    ((settlePos (distribute c a).rpt p).owed - p.owed) * c.elig ≤ a * p.patient := by
  have e1 : (distribute c a).rpt = c.rpt + a * SCALE / c.elig := by
    unfold distribute; simp [he]
  have e2 : (settlePos (distribute c a).rpt p).owed - p.owed = p.patient * (a * SCALE / c.elig) / SCALE := by
    rw [e1]
    simp only [settlePos]
    have : c.rpt + a * SCALE / c.elig - p.debt = a * SCALE / c.elig := by
      rw [hd]; exact Nat.add_sub_cancel_left ..
    rw [this]; exact Nat.add_sub_cancel_left ..
  rw [e2]
  apply Nat.le_of_mul_le_mul_right _ scale_pos
  have h1 := div_mul_le' (p.patient * (a * SCALE / c.elig)) SCALE
  have h2 := div_mul_le' (a * SCALE) c.elig
  generalize p.patient * (a * SCALE / c.elig) / SCALE = w at *
  generalize a * SCALE / c.elig = q at *
  have h3 : w * SCALE * c.elig ≤ p.patient * q * c.elig := Nat.mul_le_mul_right _ h1
  have h4 : p.patient * (q * c.elig) ≤ p.patient * (a * SCALE) := Nat.mul_le_mul_left _ h2
  have g1 : w * c.elig * SCALE = w * SCALE * c.elig := Nat.mul_right_comm ..
  have g2 : p.patient * q * c.elig = p.patient * (q * c.elig) := Nat.mul_assoc ..
  have g3 : p.patient * (a * SCALE) = a * p.patient * SCALE := by
    rw [← Nat.mul_assoc, Nat.mul_comm p.patient a]
  omega

end Lasthand
