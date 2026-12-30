/- Division lemmas the proofs share. Core Lean only: no Mathlib, no other dependency. -/
import Lasthand.Math
namespace Lasthand

theorem div_mul_le' (a b : Nat) : a / b * b ≤ a := Nat.div_mul_le_self a b

theorem lt_div_mul_add (a : Nat) {b : Nat} (hb : 0 < b) : a < a / b * b + b := by
  have := Nat.div_add_mod a b
  have := Nat.mod_lt a hb
  rw [Nat.mul_comm (a / b) b]
  omega

theorem le_ceilDiv_mul (a : Nat) {b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have := lt_div_mul_add (a + b - 1) hb
  omega

theorem ceilDiv_le {a b c : Nat} (hb : 0 < b) (h : a ≤ c * b) : ceilDiv a b ≤ c := by
  unfold ceilDiv
  have : (a + b - 1) / b < c + 1 := by
    rw [Nat.div_lt_iff_lt_mul hb, Nat.add_mul]
    omega
  omega

theorem ceilDiv_mul_lt (a : Nat) {b : Nat} (hb : 0 < b) : ceilDiv a b * b < a + b := by
  unfold ceilDiv
  have := div_mul_le' (a + b - 1) b
  omega

theorem ceilDiv_mono {a a' : Nat} (b : Nat) (h : a ≤ a') : ceilDiv a b ≤ ceilDiv a' b := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

theorem div_le_ceilDiv (a : Nat) {b : Nat} (hb : 0 < b) : a / b ≤ ceilDiv a b := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

/-- Floors of parts never pass the ceiling of the whole. -/
theorem floors_le_ceil (a p k c w : Nat) (h : p + k + c ≤ w) :
    a * p / BPS + a * k / BPS + a * c / BPS ≤ ceilDiv (a * w) BPS := by
  have h1 := div_mul_le' (a * p) BPS
  have h2 := div_mul_le' (a * k) BPS
  have h3 := div_mul_le' (a * c) BPS
  have h4 := le_ceilDiv_mul (a * w) (b := BPS) (by decide)
  have h5 : a * (p + k + c) ≤ a * w := Nat.mul_le_mul_left a h
  rw [Nat.mul_add, Nat.mul_add] at h5
  simp only [BPS] at *
  omega

end Lasthand
