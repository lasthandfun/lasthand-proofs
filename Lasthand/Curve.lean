/- The curve: k never falls, the reserves are never drained, and no path of trades makes a profit out of the curve. -/
import Lasthand.Arith
namespace Lasthand

/-! ### One trade, at any reserves -/

theorem buyOut_mul_le (n x y : Nat) : buyOut n x y * (x + n) ≤ n * y := div_mul_le' _ _

/-- A buy can't take the whole reserve (the program's `InsufficientLiquidity` check is never what saves it). -/
theorem buyOut_lt {n x y : Nat} (hx : 0 < x) (hy : 0 < y) : buyOut n x y < y := by
  unfold buyOut
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm y, Nat.add_mul]
  have := Nat.mul_pos hx hy
  omega

theorem buyOut_le {n x y : Nat} (hx : 0 < x) : buyOut n x y ≤ y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [buyOut]
  · exact Nat.le_of_lt (buyOut_lt hx hy)

/-- A buy never lowers k. -/
theorem buy_k {n x y : Nat} (hx : 0 < x) : x * y ≤ (x + n) * (y - buyOut n x y) := by
  have h := buyOut_mul_le n x y
  have hle := buyOut_le (n := n) (y := y) hx
  rw [Nat.mul_sub, Nat.add_mul, Nat.mul_comm (x + n) (buyOut n x y)]
  omega

theorem sellOut_mul_le (t x y : Nat) : sellOut t x y * (y + t) ≤ t * x := div_mul_le' _ _

theorem sellOut_le {t x y : Nat} : sellOut t x y ≤ x := by
  unfold sellOut
  apply Nat.div_le_of_le_mul
  rw [Nat.add_mul]
  omega

/-- A sell can't take all of `x`, the virtual SOL included. -/
theorem sellOut_lt {t x y : Nat} (hx : 0 < x) (hy : 0 < y) : sellOut t x y < x := by
  unfold sellOut
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm x, Nat.add_mul]
  have := Nat.mul_pos hy hx
  omega

/-- A sell never lowers k. -/
theorem sell_k {t x y : Nat} : x * y ≤ (x - sellOut t x y) * (y + t) := by
  have h := sellOut_mul_le t x y
  rw [Nat.sub_mul, Nat.mul_add, Nat.mul_comm x t]
  omega

/-- The solvency of the curve: while k is at least what it opened with and no more tokens than the supply are in or
out of the reserve, a sell's gross never passes the SOL the curve really holds. The virtual SOL is never paid out. -/
theorem sell_le_realSol {t real y : Nat} (ht : 0 < t) (hk : VSOL * SUPPLY ≤ (VSOL + real) * y)
    (hs : y + t ≤ SUPPLY) : sellOut t (VSOL + real) y ≤ real := by
  have h := sellOut_mul_le t (VSOL + real) y
  have h1 : VSOL * (y + t) ≤ (VSOL + real) * y := Nat.le_trans (Nat.mul_le_mul_left _ hs) hk
  have h2 : t * (VSOL + real) ≤ real * (y + t) := by
    rw [Nat.mul_add] at h1
    rw [Nat.add_mul] at h1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm t VSOL, Nat.mul_comm t real]
    omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h h2) (by omega)

/-- Buying and selling straight back, even with no fees, never returns more than went in. -/
theorem round_trip {n x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    sellOut (buyOut n x y) (x + n) (y - buyOut n x y) ≤ n := by
  have hlt := buyOut_lt (n := n) hx hy
  have h := sellOut_mul_le (buyOut n x y) (x + n) (y - buyOut n x y)
  have e : y - buyOut n x y + buyOut n x y = y := by omega
  rw [e] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h (buyOut_mul_le n x y)) hy

/-- A bigger buy never gets fewer tokens, a bigger sell never gets less SOL. -/
theorem buyOut_mono {n m x y : Nat} (hx : 0 < x) (h : n ≤ m) : buyOut n x y ≤ buyOut m x y := by
  unfold buyOut
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 := div_mul_le' (n * y) (x + n)
  generalize hq : n * y / (x + n) = q at *
  -- q(x+n) ≤ ny and n ≤ m, so q ≤ y, so q(x+m) = q(x+n) + q(m-n) ≤ ny + y(m-n) = my
  have hqy : q ≤ y := by
    have : q * (x + n) ≤ y * (x + n) := by
      refine Nat.le_trans h1 ?_
      rw [Nat.mul_comm n y]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right this (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  have h2 : q * d ≤ y * d := Nat.mul_le_mul_right d hqy
  have e1 : q * (x + (n + d)) = q * (x + n) + q * d := by rw [← Nat.add_assoc, Nat.mul_add]
  have e2 : (n + d) * y = n * y + y * d := by rw [Nat.add_mul, Nat.mul_comm d y]
  omega

theorem sellOut_mono {t u x y : Nat} (hy : 0 < y) (h : t ≤ u) : sellOut t x y ≤ sellOut u x y :=
  buyOut_mono hy h

/-! ### Any sequence of trades -/

/-- The reserves; `x` counts the virtual SOL. -/
structure Pool where
  x : Nat
  y : Nat

/-- Everything that moves the curve: a buy (or a buyback) of `n`, a sell of `t`, tokens put back (the Hatch's dust). -/
inductive Pool.Step : Pool → Pool → Prop
  | buy (p : Pool) (n : Nat) : Step p ⟨p.x + n, p.y - buyOut n p.x p.y⟩
  | sell (p : Pool) (t : Nat) : Step p ⟨p.x - sellOut t p.x p.y, p.y + t⟩
  | dust (p : Pool) (d : Nat) : Step p ⟨p.x, p.y + d⟩

inductive Pool.Steps : Pool → Pool → Prop
  | refl (p : Pool) : Steps p p
  | tail {p q r : Pool} : Steps p q → Step q r → Steps p r

def Pool.Open (p : Pool) : Prop := 0 < p.x ∧ 0 < p.y

theorem Pool.step_ok {p q : Pool} (h : Step p q) (hp : p.Open) : q.Open ∧ p.x * p.y ≤ q.x * q.y := by
  obtain ⟨hx, hy⟩ := hp
  cases h with
  | buy n =>
    have := buyOut_lt (n := n) hx hy
    exact ⟨⟨by simp only; omega, by simp only; omega⟩, buy_k hx⟩
  | sell t =>
    have := sellOut_lt (t := t) hx hy
    exact ⟨⟨by simp only; omega, by simp only; omega⟩, sell_k⟩
  | dust d => exact ⟨⟨hx, by simp only; omega⟩, Nat.mul_le_mul_left _ (by simp only; omega)⟩

theorem Pool.steps_ok {p q : Pool} (h : Steps p q) (hp : p.Open) : q.Open ∧ p.x * p.y ≤ q.x * q.y := by
  induction h with
  | refl => exact ⟨hp, Nat.le_refl _⟩
  | tail _ s ih =>
    have := step_ok s ih.1
    exact ⟨this.1, Nat.le_trans ih.2 this.2⟩

/-- No path of trades, of any length, takes SOL out of the curve and leaves the tokens where they were: whenever the
token reserve is back to what it was (or lower), the SOL reserve is at least what it was. -/
theorem no_free_sol {p q : Pool} (h : Pool.Steps p q) (hp : p.Open) (hy : q.y ≤ p.y) : p.x ≤ q.x := by
  have ⟨_, hk⟩ := Pool.steps_ok h hp
  have : p.x * p.y ≤ q.x * p.y := Nat.le_trans hk (Nat.mul_le_mul_left _ hy)
  exact Nat.le_of_mul_le_mul_right this hp.2

/-- …nor tokens for nothing. -/
theorem no_free_tokens {p q : Pool} (h : Pool.Steps p q) (hp : p.Open) (hx : q.x ≤ p.x) : p.y ≤ q.y := by
  have ⟨_, hk⟩ := Pool.steps_ok h hp
  have : p.x * p.y ≤ p.x * q.y := Nat.le_trans hk (Nat.mul_le_mul_right _ hx)
  exact Nat.le_of_mul_le_mul_left this hp.1

/-! ### The buyback -/

theorem cap_mul {x c w e m s : Nat} (hw : 0 < w) (hs : s ≤ x * c * min e w / (m * w)) : s * m ≤ x * c := by
  have h1 := div_mul_le' (x * c * min e w) (m * w)
  have h2 : x * c * min e w ≤ x * c * w := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have h3 := Nat.mul_le_mul_right (m * w) hs
  rw [← Nat.mul_assoc s m w] at h3
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h3 (Nat.le_trans h1 h2)) hw

/-- With s/x at most c/m, ((x+s)/x)² is at most ((m+c)/m)². -/
theorem sq_le {x s c m : Nat} (h : s * m ≤ x * c) :
    (x + s) * (x + s) * (m * m) ≤ x * x * ((m + c) * (m + c)) := by
  have a : (x + s) * m ≤ x * (m + c) := by rw [Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add_left h _
  have a2 := Nat.mul_le_mul a a
  rwa [Nat.mul_mul_mul_comm (x + s) m, Nat.mul_mul_mul_comm x (m + c)] at a2

theorem sq_cap {x s : Nat} (h : s * 1000000 ≤ x * 2496) : (x + s) * (x + s) * 1000 ≤ x * x * 1005 := by
  have a := sq_le h
  -- 1,002,496² ≤ 1.005 · 10¹²
  have b : (1000000 + 2496) * (1000000 + 2496) ≤ 1005 * 1000000000 := by decide
  have c : (1000000 * 1000000 : Nat) = 1000 * 1000000000 := by decide
  rw [c] at a
  have d := Nat.le_trans a (Nat.mul_le_mul_left (x * x) b)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at d
  exact Nat.le_of_mul_le_mul_right d (by decide)

/-- One chunk never moves the price by more than 0.5%: price after ÷ before ≤ 1.005, written without division
(price = x/y; after a spend `s` it is (x+s)/(y−out)). -/
theorem buyback_price {real res e s : Nat} (hs : s ≤ buybackCap real e) :
    (VSOL + real + s) * res * 1000 ≤ (VSOL + real) * (res - buyOut s (VSOL + real) res) * 1005 := by
  generalize hX : VSOL + real = x at *
  have hx : 0 < x := by simp only [VSOL] at hX; omega
  -- the cap: s·10⁶ ≤ x·2496
  have hcap : s * 1000000 ≤ x * 2496 := by
    unfold buybackCap at hs
    rw [hX] at hs
    exact cap_mul (by decide) hs
  -- what stays in the reserve: (res − out)(x+s) ≥ x·res
  have hk : x * res ≤ (x + s) * (res - buyOut s x res) := buy_k hx
  -- (x+s)²·1000 ≤ x²·1005
  have hsq := sq_cap hcap
  -- multiply through by x+s, then cancel it
  apply Nat.le_of_mul_le_mul_left (c := x + s) _ (by omega)
  have b1 : (x + s) * ((x + s) * res * 1000) = ((x + s) * (x + s) * 1000) * res := by grind
  have b2 : (x + s) * (x * (res - buyOut s x res) * 1005) = ((x + s) * (res - buyOut s x res)) * (x * 1005) := by
    grind
  have b3 : x * res * (x * 1005) = (x * x * 1005) * res := by grind
  rw [b1, b2]
  calc ((x + s) * (x + s) * 1000) * res ≤ (x * x * 1005) * res := Nat.mul_le_mul_right _ hsq
    _ = x * res * (x * 1005) := b3.symm
    _ ≤ _ := Nat.mul_le_mul_right _ hk

/-- The caller's tip is at most 0.5% of the chunk and never more than it. -/
theorem buyback_tip (c : Nat) : buybackTip c * BPS ≤ c * 50 ∧ buybackTip c ≤ c := by
  have h := div_mul_le' (c * BUYBACK_TIP_BPS) BPS
  unfold buybackTip
  simp only [BPS, BUYBACK_TIP_BPS] at *
  omega

end Lasthand
