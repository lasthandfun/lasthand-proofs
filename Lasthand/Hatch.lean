/- The Hatch: settling never fails, k only rises, and every bidder can be paid in full in any order. -/
import Lasthand.Arith
namespace Lasthand

/-! ### Settling -/

theorem hatchX1_eq {q : Nat} (h : q < SUPPLY) : hatchX1 q = ceilDiv (VSOL * SUPPLY) (SUPPLY - q) := by
  unfold hatchX1 ceilDiv
  congr 1
  omega


/-- The Hatch's SOL leaves k at least where it was. -/
theorem hatch_k {q : Nat} (h : q < SUPPLY) : VSOL * SUPPLY ≤ hatchX1 q * (SUPPLY - q) := by
  rw [hatchX1_eq h]
  exact le_ceilDiv_mul _ (by omega)

theorem hatchX1_ge {q : Nat} (h : q < SUPPLY) : VSOL ≤ hatchX1 q := by
  have hk := hatch_k h
  have : VSOL * SUPPLY ≤ hatchX1 q * SUPPLY := Nat.le_trans hk (Nat.mul_le_mul_left _ (by omega))
  exact Nat.le_of_mul_le_mul_right this (by decide)

/-- What bidders pay covers what enters the curve: the pot's part is never negative. -/
theorem hatch_cost_covers {q : Nat} (h : q < SUPPLY) : hatchX1 q - VSOL ≤ hatchCost q := by
  have hge := hatchX1_ge h
  -- x₁ ≤ x₀ + ⌈q·x₁ / y₁⌉, since (x₀ + c)·y₁ ≥ x₀·y₁ + q·x₁ ≥ x₀·y₁ + q·x₀ = x₀·y₀
  have h1 : hatchX1 q ≤ VSOL + hatchCost q := by
    rw [hatchX1_eq h]
    apply ceilDiv_le (by omega)
    have hc := le_ceilDiv_mul (q * hatchX1 q) (b := SUPPLY - q) (by omega)
    have hq : q * VSOL ≤ q * hatchX1 q := Nat.mul_le_mul_left q hge
    have hs : VSOL * SUPPLY = VSOL * (SUPPLY - q) + q * VSOL := by
      rw [Nat.mul_comm q VSOL, ← Nat.mul_add]
      congr 1; omega
    unfold hatchCost
    rw [Nat.add_mul]
    omega
  omega

theorem hatchCost_zero : hatchCost 0 = 0 := by decide

theorem backOff_le (bid q : Nat) : backOff bid q ≤ q := by
  induction q with
  | zero => simp [backOff]
  | succ q ih =>
    unfold backOff
    split
    · omega
    · exact Nat.le_refl _

/-- The tokens sold are always ones the bids pay for, whatever the square root's guess was. -/
theorem backOff_affordable (bid q : Nat) : hatchCost (backOff bid q) ≤ bid := by
  induction q with
  | zero => simp [backOff, hatchCost_zero]
  | succ q ih =>
    unfold backOff
    split
    · exact ih
    · omega

theorem hatch_lt : HATCH_TOKENS < SUPPLY := by decide

/-- Settling never fails, for any total of bids and any square root. The lamports all go somewhere, at most a fifth of
the supply is sold, and k doesn't fall. -/
theorem settle_total (isqrt : Nat → Nat) (bid : Nat) :
    ∃ o, settleHatch isqrt bid = some o ∧ o.tokens ≤ HATCH_TOKENS ∧ o.solUsed ≤ bid
      ∧ o.solUsed = o.curveSol + o.pot
      ∧ VSOL * SUPPLY ≤ (VSOL + o.curveSol) * (SUPPLY - o.tokens) := by
  unfold settleHatch
  have key : ∀ q used, q ≤ HATCH_TOKENS → hatchCost q ≤ used → used ≤ bid →
      ∃ o, outcome q used = some o ∧ o.tokens ≤ HATCH_TOKENS ∧ o.solUsed ≤ bid
        ∧ o.solUsed = o.curveSol + o.pot
        ∧ VSOL * SUPPLY ≤ (VSOL + o.curveSol) * (SUPPLY - o.tokens) := by
    intro q used hq hc hu
    have hl : q < SUPPLY := Nat.lt_of_le_of_lt hq hatch_lt
    have h1 := hatch_cost_covers hl
    have h2 := hatchX1_ge hl
    have hle : hatchX1 q - VSOL ≤ used := by omega
    refine ⟨⟨q, used, hatchX1 q - VSOL, used - (hatchX1 q - VSOL)⟩, ?_, hq, hu, ?_, ?_⟩
    · unfold outcome
      simp only [hle, ite_true]
    · simp only; omega
    · simp only
      have e : VSOL + (hatchX1 q - VSOL) = hatchX1 q := by omega
      rw [e]
      exact hatch_k hl
  split
  · exact ⟨_, rfl, by simp, by simp, rfl, by simp⟩
  · split
    · exact key _ _ (Nat.le_refl _) (Nat.le_refl _) (by omega)
    · refine key _ _ ?_ (backOff_affordable _ _) (Nat.le_refl _)
      refine Nat.le_trans (backOff_le _ _) ?_
      unfold guess
      refine Nat.le_trans (Nat.min_le_right _ _) (by omega)

theorem half_div {a c s root : Nat} (ha : a = (c + c) * s) (h : c ≤ root) : a / (root + c) ≤ s := by
  apply Nat.div_le_of_le_mul
  rw [ha]
  exact Nat.mul_le_mul_right s (by omega)

/-- The subtraction `y₀ − u` the Rust checks: `u ≤ y₀` as soon as the root is at least x₀·2²⁶, which an integer square
root of the radicand is. -/
theorem guess_sub {root : Nat} (h : VSOL * 2 ^ 26 ≤ root) :
    2 * VSOL * SUPPLY * 2 ^ 26 / (root + VSOL * 2 ^ 26) ≤ SUPPLY :=
  half_div (by decide) h

theorem root_ge {bid root : Nat} (h : radicand bid < (root + 1) * (root + 1)) : VSOL * 2 ^ 26 ≤ root := by
  have h1 : (VSOL * 2 ^ 26) * (VSOL * 2 ^ 26) ≤ radicand bid := by
    have e : (VSOL * 2 ^ 26) * (VSOL * 2 ^ 26) = VSOL * VSOL * 2 ^ 52 := by decide
    rw [e]
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 := Nat.lt_of_le_of_lt h1 h
  exact Nat.le_of_lt_succ (Nat.mul_self_lt_mul_self_iff.1 h2)

/-! ### Paying the bidders -/

theorem floors_sum (T N : Nat) : ∀ bids : List Nat,
    (bids.map fun b => b * N / T).sum * T ≤ bids.sum * N := by
  intro bids
  induction bids with
  | nil => simp
  | cons b bs ih =>
    have := div_mul_le' (b * N) T
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

theorem ceils_sum (T U : Nat) (hT : 0 < T) : ∀ bids : List Nat,
    bids.sum * U ≤ (bids.map fun b => ceilDiv (b * U) T).sum * T := by
  intro bids
  induction bids with
  | nil => simp
  | cons b bs ih =>
    have := le_ceilDiv_mul (b * U) hT
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

/-- All the bidders' tokens together are at most what the Hatch sold. -/
theorem shares_le_sold {bids : List Nat} {tokens : Nat} (h : 0 < bids.sum) :
    (bids.map fun b => hatchTokensOf b bids.sum tokens).sum ≤ tokens := by
  have := floors_sum bids.sum tokens bids
  rw [Nat.mul_comm bids.sum tokens] at this
  exact Nat.le_of_mul_le_mul_right this h

theorem used_le_bid {b T U : Nat} (hT : 0 < T) (h : U ≤ T) : hatchUsedOf b T U ≤ b :=
  ceilDiv_le hT (Nat.mul_le_mul_left b h)

theorem refunds_used {T U : Nat} (hT : 0 < T) (hu : U ≤ T) : ∀ bids : List Nat,
    (bids.map fun b => b - hatchUsedOf b T U).sum + (bids.map fun b => hatchUsedOf b T U).sum = bids.sum := by
  intro bids
  induction bids with
  | nil => simp
  | cons b bs ih =>
    have := used_le_bid (b := b) hT hu
    simp only [List.map_cons, List.sum_cons]
    omega

/-- All the refunds together are at most what the settle left unused: the escrow always covers them, so a refund is
never cut short, whoever claims first. -/
theorem refunds_le_escrow {bids : List Nat} {used : Nat} (h : 0 < bids.sum) (hu : used ≤ bids.sum) :
    (bids.map fun b => b - hatchUsedOf b bids.sum used).sum + used ≤ bids.sum := by
  have h1 := refunds_used h hu bids
  have h2 := ceils_sum bids.sum used h bids
  rw [Nat.mul_comm bids.sum used] at h2
  have h3 := Nat.le_of_mul_le_mul_right h2 h
  unfold hatchUsedOf at *
  omega

/-- A bid's unlock: never more than its tokens, never falling, all of it after 10 minutes. -/
theorem vested_le (n e : Nat) : vested n e ≤ n := by
  unfold vested
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm UNLOCK_SECS n]
  exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)

theorem vested_mono {n e f : Nat} (h : e ≤ f) : vested n e ≤ vested n f :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

theorem vested_all {n e : Nat} (h : 600 ≤ e) : vested n e = n := by
  unfold vested
  rw [Nat.min_eq_right (by simpa [UNLOCK_SECS] using h)]
  exact Nat.mul_div_cancel _ (by decide)

end Lasthand
