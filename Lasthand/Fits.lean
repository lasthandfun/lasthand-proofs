/-
No overflow: every intermediate the Rust computes fits the type it's computed in, and every `as u64` is lossless, so
the `Nat` definitions here and the machine arithmetic there agree. Inputs are any u64 unless a bound is stated (and
then it's one the ledger proves: no more than SUPPLY tokens, no more than 2^64 lamports anywhere).
-/
import Lasthand.Ledger
import Lasthand.Positions
namespace Lasthand

def U64 : Nat := 18446744073709551616
def U128 : Nat := 340282366920938463463374607431768211456

theorem u_sizes : U64 = 2 ^ 64 ∧ U128 = 2 ^ 128 := by decide

theorem mul_fits {a b A B N : Nat} (ha : a < A) (hb : b ≤ B) (hN : A * B ≤ N) (hB : 0 < B) : a * b < N := by
  have h1 : a * b ≤ a * B := Nat.mul_le_mul_left a hb
  have h2 : a * B < A * B := Nat.mul_lt_mul_of_pos_right ha hB
  omega

theorem tier_flat : ∀ r ∈ tiers, flatBps r ≤ 80 ∧ r.platform ≤ 60 ∧ r.pot ≤ 360 := by decide

/-! ### fees (math.rs `fees`, `flat_shares`, `sell_fees`, `mark_fee`) -/

/-- `a * (flat + pot)` in u128, with the 9,999 `div_ceil` may add; the total and each share fit u64 (they're ≤ a). -/
theorem fees_fit {a : Nat} {r : Rates} (ha : a < U64) (hr : r ∈ tiers) {f : Fees} (h : fees a r = some f) :
    a * (flatBps r + r.pot) + BPS < U128 ∧ f.total < U64 := by
  have h1 : a * (flatBps r + r.pot) < U64 * 440 := mul_fits ha (tier_rates r hr) (Nat.le_refl _) (by decide)
  have h2 : U64 * 440 + BPS ≤ U128 := by decide
  exact ⟨by omega, Nat.lt_of_le_of_lt (fee_le_amount hr h) ha⟩

theorem share_fits {a bps : Nat} (ha : a < U64) (hb : bps ≤ 10000) : a * bps < U128 ∧ a * bps / BPS < U64 := by
  refine ⟨mul_fits ha hb (by decide) (by decide), Nat.lt_of_le_of_lt ?_ ha⟩
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm BPS a]
  exact Nat.mul_le_mul_left a hb

theorem openFee_fits {a s : Nat} (ha : a < U64) : a * openFeeBps s + BPS < U128 := by
  have h1 : a * openFeeBps s < U64 * 1000 := mul_fits ha (openFee_le s) (Nat.le_refl _) (by decide)
  have h2 : U64 * 1000 + BPS ≤ U128 := by decide
  omega

theorem light_fits {t : Nat} {ps : List Part} (hsum : partTokens ps = t) (ht : t ≤ SUPPLY)
    (hb : ∀ p ∈ ps, p.bps ≤ 440) : light ps ≤ SUPPLY * 440 := by
  have h := light_le hb
  rw [hsum] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ ht)

/-- `gross × (flat·t + light)` in u128: the one product that could pass it for arbitrary u64s, and can't, since no one
sells more than the supply. -/
theorem sellFees_fit {gross t : Nat} {ps : List Part} {r : Rates} (hg : gross < U64) (hr : r ∈ tiers)
    (hsum : partTokens ps = t) (ht : t ≤ SUPPLY) (hb : ∀ p ∈ ps, p.bps ≤ 440) :
    gross * (flatBps r * t + light ps) + t * BPS < U128 := by
  have h1 := light_fits hsum ht hb
  have h2 : flatBps r * t ≤ 80 * SUPPLY := Nat.mul_le_mul (tier_flat r hr).1 ht
  have h3 : flatBps r * t + light ps ≤ SUPPLY * 520 := by omega
  have h4 : gross * (flatBps r * t + light ps) < U64 * (SUPPLY * 520) := mul_fits hg h3 (Nat.le_refl _) (by decide)
  have h5 : t * BPS ≤ SUPPLY * BPS := Nat.mul_le_mul_right _ ht
  have h6 : U64 * (SUPPLY * 520) + SUPPLY * BPS ≤ U128 := by decide
  omega

theorem mark_fits {gross bps : Nat} (m : Bool) (hg : gross < U64) :
    gross * min bps MAX_MARK_FEE_BPS + BPS < U128 ∧ markFee m bps gross < U64 := by
  have hb : min bps MAX_MARK_FEE_BPS ≤ 200 := Nat.min_le_right ..
  constructor
  · have h1 : gross * min bps MAX_MARK_FEE_BPS < U64 * 200 := mul_fits hg hb (Nat.le_refl _) (by decide)
    have h2 : U64 * 200 + BPS ≤ U128 := by decide
    omega
  · unfold markFee
    split
    · refine Nat.lt_of_le_of_lt ?_ hg
      apply ceilDiv_le (by decide)
      exact Nat.mul_le_mul_left _ (Nat.le_trans hb (by decide))
    · decide

/-! ### the curve -/

theorem buy_fits {net x y : Nat} (hn : net < U64) (hy : y ≤ SUPPLY) (hx : 0 < x) :
    net * y < U128 ∧ buyOut net x y < U64 := by
  refine ⟨mul_fits hn hy (by decide) (by decide), ?_⟩
  exact Nat.lt_of_le_of_lt (Nat.le_trans (buyOut_le hx) hy) (by decide)

theorem sell_fits {t real y : Nat} (ht : 0 < t) (hr : real < U64) (hk : VSOL * SUPPLY ≤ (VSOL + real) * y)
    (hs : y + t ≤ SUPPLY) : t * (VSOL + real) < U128 ∧ sellOut t (VSOL + real) y < U64 := by
  constructor
  · rw [Nat.mul_comm]
    have : VSOL + real < VSOL + U64 := by omega
    exact mul_fits this (by omega : t ≤ SUPPLY) (by decide) (by decide)
  · exact Nat.lt_of_le_of_lt (sell_le_realSol ht hk hs) hr

theorem buyback_fits {real e : Nat} (hr : real < U64) :
    (VSOL + real) * BUYBACK_CHUNK_PPM * min e BUYBACK_WINDOW_SECS < U128 ∧ buybackCap real e < U64 := by
  have hx : VSOL + real < VSOL + U64 := by omega
  have h1 : (VSOL + real) * BUYBACK_CHUNK_PPM < (VSOL + U64) * BUYBACK_CHUNK_PPM :=
    Nat.mul_lt_mul_of_pos_right hx (by decide)
  have hm : min e BUYBACK_WINDOW_SECS ≤ BUYBACK_WINDOW_SECS := Nat.min_le_right ..
  have h2 : (VSOL + real) * BUYBACK_CHUNK_PPM * min e BUYBACK_WINDOW_SECS
      < (VSOL + U64) * BUYBACK_CHUNK_PPM * BUYBACK_WINDOW_SECS := mul_fits h1 hm (Nat.le_refl _) (by decide)
  refine ⟨Nat.lt_of_lt_of_le h2 (by decide), ?_⟩
  unfold buybackCap
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  exact Nat.lt_of_lt_of_le h2 (by decide)

/-! ### the Hatch -/

theorem hatchX1_le {q : Nat} (h : q ≤ HATCH_TOKENS) : hatchX1 q ≤ 162500000000 := by
  have hl : q < SUPPLY := Nat.lt_of_le_of_lt h hatch_lt
  rw [hatchX1_eq hl]
  apply ceilDiv_le (by omega)
  have h1 : SUPPLY - HATCH_TOKENS ≤ SUPPLY - q := by omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 162500000000 h1)
  decide

theorem hatchCost_fits {q : Nat} (h : q ≤ HATCH_TOKENS) : q * hatchX1 q + SUPPLY < U128 ∧ hatchCost q < U64 := by
  have h1 : q * hatchX1 q ≤ HATCH_TOKENS * 162500000000 := Nat.mul_le_mul h (hatchX1_le h)
  have h2 : HATCH_TOKENS * 162500000000 + SUPPLY < U128 := by decide
  refine ⟨by omega, ?_⟩
  have hl : q < SUPPLY := Nat.lt_of_le_of_lt h hatch_lt
  have : hatchCost q ≤ 40625000000 := by
    unfold hatchCost
    apply ceilDiv_le (Nat.sub_pos_of_lt hl)
    have h3 : SUPPLY - HATCH_TOKENS ≤ SUPPLY - q := by omega
    refine Nat.le_trans h1 (Nat.le_trans ?_ (Nat.mul_le_mul_left 40625000000 h3))
    decide
  exact Nat.lt_of_le_of_lt this (by decide)

/-- The settle's scaled radicand: the branch that takes the root has bids below the full cost. -/
theorem radicand_fits {bid : Nat} (h : bid < hatchCost HATCH_TOKENS) : radicand bid < U128 := by
  have h1 : 4 * (bid - 2) * VSOL ≤ 4 * hatchCost HATCH_TOKENS * VSOL :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.sub_le ..) (Nat.le_of_lt h)))
  have h2 : VSOL * VSOL + 4 * (bid - 2) * VSOL ≤ VSOL * VSOL + 4 * hatchCost HATCH_TOKENS * VSOL :=
    Nat.add_le_add_left h1 _
  unfold radicand
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h2) (by decide)

theorem root_small {bid root : Nat} (hb : bid < hatchCost HATCH_TOKENS) (h : root * root ≤ radicand bid) :
    root < U64 ∧ root + VSOL * 2 ^ 26 < U128 ∧ 2 * VSOL * SUPPLY * 2 ^ 26 < U128 := by
  have h1 : root * root < U64 * U64 := Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le (radicand_fits hb) (by decide))
  have h2 : root < U64 := Nat.mul_self_lt_mul_self_iff.1 h1
  refine ⟨h2, ?_, by decide⟩
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h2 _) (by decide)

theorem hatchShare_fits {b T U N : Nat} (hb : b < U64) (hU : U < U64) (hN : N < U64) (hT : T < U64) :
    b * N < U128 ∧ b * U + T < U128 := by
  have h1 : b * N < U64 * (U64 - 1) := mul_fits hb (by omega) (Nat.le_refl _) (by decide)
  have h2 : b * U < U64 * (U64 - 1) := mul_fits hb (by omega) (Nat.le_refl _) (by decide)
  have h3 : U64 * (U64 - 1) + U64 ≤ U128 := by decide
  generalize b * N = p at *
  generalize b * U = q at *
  generalize U64 * (U64 - 1) = w at *
  omega

theorem vested_fits {n e : Nat} (hn : n < U64) : n * min e UNLOCK_SECS < U128 :=
  mul_fits hn (Nat.min_le_right ..) (by decide) (by decide)

/-! ### rewards -/

theorem distribute_fits {a : Nat} (ha : a < U64) : a * SCALE < U128 := mul_fits ha (Nat.le_refl _) (by decide) (by decide)

theorem forfeit_fits {o t b : Nat} (ho : o < U64) (hb : b < U64) : o * min t b < U128 := by
  have : min t b ≤ U64 := by omega
  exact mul_fits ho this (by decide) (by decide)

/-- Every counter on the coin fits u64 whenever the account's lamports do, and they're real lamports. -/
theorem counters_fit {s : St} (h : Steps St.launch s) (hl : s.lamports < U64) :
    s.realSol < U64 ∧ s.platform < U64 ∧ s.keeper < U64 ∧ s.creator < U64 ∧ s.r.pot < U64 ∧ s.r.buyback < U64
      ∧ s.solLeft < U64 ∧ s.reserve ≤ SUPPLY ∧ s.tokLeft ≤ SUPPLY ∧ s.burned ≤ SUPPLY := by
  have i := inv_reachable h
  have h1 := i.sol
  have h2 := i.supply
  have h3 := i.rewards.buyback_le
  unfold St.owes at h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `settle`'s checked product and `u64::try_from` never fail, and neither does adding it to what was owed: no holder
can be locked out of selling or claiming by the rewards maths. -/
theorem settle_fits {s : St} (h : Steps St.launch s) (hl : s.lamports < U64) {p : Pos} (hp : p ∈ s.r.ps) :
    p.debt ≤ s.r.rpt ∧ p.patient * (s.r.rpt - p.debt) < U128 ∧ (settlePos s.r.rpt p).owed < U64 := by
  have i := inv_reachable h
  have hpot : s.r.pot < U64 := (counters_fit h hl).2.2.2.2.1
  refine ⟨i.rewards.debt p hp, ?_, ?_⟩
  · have h1 := settle_product hp i.rewards
    have h2 := distribute_fits hpot
    omega
  · have h1 := (every_claim_covered h).1
    obtain ⟨pre, post, e⟩ := List.append_of_mem hp
    rw [e, sum_split] at h1
    omega

/-- `reweigh`'s `checked_sub` never fails. -/
theorem reweigh_ok {s : St} (h : Steps St.launch s) {p : Pos} (hp : p ∈ s.r.ps) : p.patient ≤ s.r.elig := by
  have he := (inv_reachable h).rewards.elig
  obtain ⟨pre, post, e⟩ := List.append_of_mem hp
  rw [e, patients_append, patients_cons] at he
  omega

/-- The accumulator rises by at most 10^18 for each lamport spread (with one token unit patient), so a u128 holds it
until 3.4·10^20 lamports (340 billion SOL) have been spread on one coin. -/
theorem rpt_growth (c : R) (a : Nat) : (distribute c a).rpt ≤ c.rpt + a * SCALE := by
  unfold distribute
  split
  · exact Nat.le_add_right ..
  · exact Nat.add_le_add_left (Nat.div_le_self ..) _

theorem rpt_room : 340 * 10 ^ 18 * SCALE < U128 := by decide

end Lasthand
