/- Fees: they add up, they're capped, and they never make an honest trade fail. -/
import Lasthand.Arith
namespace Lasthand

theorem feesOf_sum {total gross : Nat} {r : Rates} {f : Fees} (h : feesOf total gross r = some f) :
    f.total = total ∧ f.platform + f.keeper + f.creator + f.pot = f.total := by
  unfold feesOf at h
  simp only at h
  split at h
  · cases h; exact ⟨rfl, by simp only; omega⟩
  · cases h

/-- Fees on any amount at any rates are computed (never refused), add up exactly, and are the rounded-up rate. -/
theorem fees_some (a : Nat) (r : Rates) :
    ∃ f, fees a r = some f ∧ f.total = ceilDiv (a * (flatBps r + r.pot)) BPS
      ∧ f.platform + f.keeper + f.creator + f.pot = f.total := by
  have hle := floors_le_ceil a r.platform KEEPER_BPS CREATOR_BPS (flatBps r + r.pot) (by unfold flatBps; omega)
  have hs : ∃ f, fees a r = some f := by
    unfold fees feesOf
    simp only [hle, ite_true]
    exact ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hs
  have := feesOf_sum (f := f) (by simpa [fees] using hf)
  exact ⟨f, hf, this⟩

/-- Every tier the program knows takes at most 4.4% before the hold-time part. -/
theorem tier_rates : ∀ r ∈ tiers, flatBps r + r.pot ≤ 440 := by decide

/-- A fee never passes the amount it's on. -/
theorem fee_le_amount {a : Nat} {r : Rates} (hr : r ∈ tiers) {f : Fees} (h : fees a r = some f) :
    f.total ≤ a := by
  obtain ⟨g, hg, ht, _⟩ := fees_some a r
  rw [h] at hg; cases hg
  rw [ht]
  apply ceilDiv_le (by decide)
  exact Nat.mul_le_mul_left a (by have := tier_rates r hr; simp only [BPS]; omega)

/-- …and is within a lamport of the exact rate, rounded the pool's way. -/
theorem fee_rounding {a : Nat} {r : Rates} {f : Fees} (h : fees a r = some f) :
    a * (flatBps r + r.pot) ≤ f.total * BPS ∧ f.total * BPS < a * (flatBps r + r.pot) + BPS := by
  obtain ⟨g, hg, ht, _⟩ := fees_some a r
  rw [h] at hg; cases hg
  rw [ht]
  exact ⟨le_ceilDiv_mul _ (by decide), ceilDiv_mul_lt _ (by decide)⟩

/-- The open fee: at most 10%, never rising with time, gone from 30 s on. -/
theorem openFee_le (s : Nat) : openFeeBps s ≤ 1000 := by
  unfold openFeeBps
  split
  · apply Nat.div_le_of_le_mul
    simp only [OPEN_FEE_BPS, OPEN_SECS] at *; omega
  · omega

theorem openFee_anti {s t : Nat} (h : s ≤ t) : openFeeBps t ≤ openFeeBps s := by
  unfold openFeeBps
  split
  · rw [ite_eq_left (by omega)]
    apply Nat.div_le_div_right
    simp only [OPEN_FEE_BPS, OPEN_SECS] at *; omega
  · omega

theorem openFee_over {s : Nat} (h : 30 ≤ s) : openFeeBps s = 0 := by
  unfold openFeeBps OPEN_SECS
  rw [ite_eq_right (by omega)]

/-- A buy's lamports all go somewhere: the curve, the fees or the open fee. -/
theorem buy_conserves {solIn real res o : Nat} {r : Rates} {q : Buy} (h : quoteBuyAt solIn real res o r = some q) :
    q.net + q.fees.total + q.openFee = solIn
      ∧ q.fees.platform + q.fees.keeper + q.fees.creator + q.fees.pot = q.fees.total
      ∧ q.tokensOut = buyOut q.net (VSOL + real) res ∧ fees solIn r = some q.fees := by
  unfold quoteBuyAt at h
  split at h
  · cases h
  · rename_i f hf
    simp only at h
    split at h
    · cases h
      obtain ⟨g, hg, _, hs⟩ := fees_some solIn r
      rw [hf] at hg; cases hg
      refine ⟨by simp only; omega, hs, rfl, hf⟩
    · cases h

/-- The most a buy pays on top of the curve: 4.4%, plus up to 10% in the first 30 s, plus rounding (2 lamports). -/
theorem buy_fee_cap {solIn real res s : Nat} {r : Rates} (hr : r ∈ tiers) {q : Buy}
    (h : quoteBuyAt solIn real res (openFeeBps s) r = some q) :
    (q.fees.total + q.openFee) * BPS < solIn * 1440 + 2 * BPS := by
  have hc := buy_conserves h
  have ⟨_, h2⟩ := fee_rounding hc.2.2.2
  have ho : q.openFee = ceilDiv (solIn * openFeeBps s) BPS := by
    unfold quoteBuyAt at h
    split at h
    · cases h
    · simp only at h
      split at h
      · cases h; rfl
      · cases h
  have h3 := ceilDiv_mul_lt (solIn * openFeeBps s) (b := BPS) (by decide)
  rw [← ho] at h3
  have h4 : solIn * (flatBps r + r.pot) ≤ solIn * 440 := Nat.mul_le_mul_left _ (tier_rates r hr)
  have h5 : solIn * openFeeBps s ≤ solIn * 1000 := Nat.mul_le_mul_left _ (openFee_le s)
  rw [Nat.add_mul]
  omega

/-! ### Sells -/

/-- Parts that make up the whole sale cost at least the flat rates, so the pot's share never underflows. -/
theorem sellFees_some (gross t : Nat) (ps : List Part) (r : Rates) :
    ∃ f, sellFees gross t ps r = some f ∧ f.platform + f.keeper + f.creator + f.pot = f.total
      ∧ (0 < t → f.total = sellTotal gross t ps r) := by
  unfold sellFees
  by_cases ht : t = 0
  · obtain ⟨f, hf, _, hs⟩ := fees_some gross r
    exact ⟨f, by simp [ht, hf], hs, by omega⟩
  · have ht' : 0 < t := by omega
    have hflat : ceilDiv (gross * flatBps r) BPS ≤ sellTotal gross t ps r := by
      unfold sellTotal
      apply ceilDiv_le (by decide)
      have h := le_ceilDiv_mul (gross * (flatBps r * t + light ps)) (b := t * BPS) (Nat.mul_pos ht' (by decide))
      have h' : gross * (flatBps r * t) ≤ gross * (flatBps r * t + light ps) := Nat.mul_le_mul_left _ (by omega)
      have h'' : (gross * flatBps r) * t
          ≤ (ceilDiv (gross * (flatBps r * t + light ps)) (t * BPS) * BPS) * t := by
        have e1 : (gross * flatBps r) * t = gross * (flatBps r * t) := Nat.mul_assoc ..
        have e2 : (ceilDiv (gross * (flatBps r * t + light ps)) (t * BPS) * BPS) * t
            = ceilDiv (gross * (flatBps r * t + light ps)) (t * BPS) * (t * BPS) := by
          rw [Nat.mul_assoc, Nat.mul_comm BPS t]
        omega
      exact Nat.le_of_mul_le_mul_right h'' ht'
    have hle := floors_le_ceil gross r.platform KEEPER_BPS CREATOR_BPS (flatBps r) (by unfold flatBps; omega)
    have hp := Nat.le_trans hle hflat
    have hs : ∃ f, feesOf (sellTotal gross t ps r) gross r = some f := by
      unfold feesOf
      simp only [hp, ite_true]
      exact ⟨_, rfl⟩
    obtain ⟨f, hf⟩ := hs
    have hsum := feesOf_sum hf
    exact ⟨f, by simp [ht, hf], hsum.2, fun _ => hsum.1⟩

theorem light_le {ps : List Part} {m : Nat} (h : ∀ p ∈ ps, p.bps ≤ m) : light ps ≤ partTokens ps * m := by
  induction ps with
  | nil => simp [light, partTokens]
  | cons p ps ih =>
    have h1 := ih fun q hq => h q (by simp [hq])
    have h2 : p.tokens * p.bps ≤ p.tokens * m := Nat.mul_le_mul_left _ (h p (by simp))
    simp only [light, partTokens, List.map_cons, List.sum_cons, Nat.add_mul] at *
    omega

theorem le_light {ps : List Part} {m : Nat} (h : ∀ p ∈ ps, m ≤ p.bps) : partTokens ps * m ≤ light ps := by
  induction ps with
  | nil => simp [light, partTokens]
  | cons p ps ih =>
    have h1 := ih fun q hq => h q (by simp [hq])
    have h2 : p.tokens * m ≤ p.tokens * p.bps := Nat.mul_le_mul_left _ (h p (by simp))
    simp only [light, partTokens, List.map_cons, List.sum_cons, Nat.add_mul] at *
    omega

/-- Every part's rate, whatever its label (at most 100), is between the tier's pot rate and 80 bps above it. -/
theorem exitFee_range (label : Nat) (hl : label ≤ 100) (r : Rates) :
    r.pot ≤ exitFeeBps label r ∧ exitFeeBps label r ≤ r.pot + 80 := by
  unfold exitFeeBps; omega

theorem transferred_range (r : Rates) :
    r.pot ≤ transferredFeeBps r ∧ transferredFeeBps r ≤ r.pot + 80 := by
  unfold transferredFeeBps TRANSFERRED_EXTRA_BPS; omega

/-- The mark (note 42) adds at most 2% whatever the config says, and nothing to an unmarked wallet. -/
theorem mark_cap (m : Bool) (bps gross : Nat) : markFee m bps gross * BPS < gross * 200 + BPS := by
  unfold markFee
  split
  · have := ceilDiv_mul_lt (gross * min bps MAX_MARK_FEE_BPS) (b := BPS) (by decide)
    have h : gross * min bps MAX_MARK_FEE_BPS ≤ gross * 200 :=
      Nat.mul_le_mul_left _ (Nat.min_le_right bps MAX_MARK_FEE_BPS)
    omega
  · simp [BPS]

theorem mark_none (bps gross : Nat) : markFee false bps gross = 0 := rfl

/-- A sell's fees before the mark: at least the tier's flat Light Fee and at most 5.2%, plus rounding. -/
theorem sell_fee_range {gross t : Nat} {ps : List Part} {r : Rates} (hr : r ∈ tiers) (ht : 0 < t)
    (hsum : partTokens ps = t) (hb : ∀ p ∈ ps, r.pot ≤ p.bps ∧ p.bps ≤ r.pot + 80) {f : Fees}
    (h : sellFees gross t ps r = some f) :
    gross * (flatBps r + r.pot) ≤ f.total * BPS ∧ f.total * BPS < gross * 520 + BPS := by
  obtain ⟨g, hg, _, htot⟩ := sellFees_some gross t ps r
  rw [h] at hg; cases hg
  have hf := htot ht
  have hl1 := le_light (ps := ps) (m := r.pot) fun p hp => (hb p hp).1
  have hl2 := light_le (ps := ps) (m := r.pot + 80) fun p hp => (hb p hp).2
  rw [hsum] at hl1 hl2
  have hpos : 0 < t * BPS := Nat.mul_pos ht (by decide)
  have up := le_ceilDiv_mul (gross * (flatBps r * t + light ps)) hpos
  have dn := ceilDiv_mul_lt (gross * (flatBps r * t + light ps)) hpos
  have htier := tier_rates r hr
  rw [hf]
  unfold sellTotal
  generalize ceilDiv (gross * (flatBps r * t + light ps)) (t * BPS) = c at *
  have ec : c * (t * BPS) = (c * BPS) * t := by rw [Nat.mul_comm t BPS, Nat.mul_assoc]
  rw [ec] at up dn
  constructor
  · apply Nat.le_of_mul_le_mul_right _ ht
    refine Nat.le_trans ?_ up
    have : gross * (flatBps r + r.pot) * t = gross * (flatBps r * t + t * r.pot) := by
      rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_comm r.pot t]
    rw [this]
    exact Nat.mul_le_mul_left _ (by omega)
  · apply Nat.lt_of_mul_lt_mul_right (a := t)
    refine Nat.lt_of_lt_of_le dn ?_
    have h1 : gross * (flatBps r * t + light ps) ≤ gross * (520 * t) := by
      apply Nat.mul_le_mul_left
      have : flatBps r * t + t * (r.pot + 80) = (flatBps r + r.pot + 80) * t := by
        rw [Nat.mul_comm t, ← Nat.add_mul, Nat.add_assoc]
      have h2 : (flatBps r + r.pot + 80) * t ≤ 520 * t := Nat.mul_le_mul_right t (by omega)
      omega
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm BPS t]
    omega

/-- So the fees never pass the sale's gross, and no sell can fail on them. -/
theorem sell_fee_le_gross {gross t : Nat} {ps : List Part} {r : Rates} (hr : r ∈ tiers) (ht : 0 < t)
    (hsum : partTokens ps = t) (hb : ∀ p ∈ ps, r.pot ≤ p.bps ∧ p.bps ≤ r.pot + 80) {f : Fees}
    (h : sellFees gross t ps r = some f) : f.total ≤ gross := by
  have := (sell_fee_range hr ht hsum hb h).2
  by_cases hg : gross = 0
  · simp only [BPS] at *; omega
  · simp only [BPS] at *; omega

theorem quoteSell_some {t real res : Nat} {ps : List Part} {r : Rates} (hr : r ∈ tiers) (ht : 0 < t)
    (hsum : partTokens ps = t) (hb : ∀ p ∈ ps, r.pot ≤ p.bps ∧ p.bps ≤ r.pot + 80) :
    ∃ q, quoteSellParts t real res ps r = some q ∧ q.gross = sellOut t (VSOL + real) res
      ∧ q.solOut + q.fees.total = q.gross
      ∧ q.fees.platform + q.fees.keeper + q.fees.creator + q.fees.pot = q.fees.total := by
  obtain ⟨f, hf, hs, _⟩ := sellFees_some (sellOut t (VSOL + real) res) t ps r
  have hle := sell_fee_le_gross hr ht hsum hb hf
  refine ⟨⟨sellOut t (VSOL + real) res, sellOut t (VSOL + real) res - f.total, f⟩, ?_, rfl, ?_, hs⟩
  · unfold quoteSellParts
    simp only [hf, hle, ite_true]
  · simp only; omega

theorem sell_conserves {t real res : Nat} {ps : List Part} {r : Rates} {q : Sell}
    (h : quoteSellParts t real res ps r = some q) :
    q.gross = sellOut t (VSOL + real) res ∧ q.solOut + q.fees.total = q.gross
      ∧ q.fees.platform + q.fees.keeper + q.fees.creator + q.fees.pot = q.fees.total := by
  unfold quoteSellParts at h
  simp only at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
      obtain ⟨g, hg, hs, _⟩ := sellFees_some (sellOut t (VSOL + real) res) t ps r
      rw [hf] at hg; cases hg
      exact ⟨rfl, by simp only; omega, hs⟩
    · cases h

/-- With the mark, everything a sell can be charged: 7.2%, plus rounding (2 lamports). -/
theorem sell_total_cap {t real res bps : Nat} {m : Bool} {ps : List Part} {r : Rates} (hr : r ∈ tiers) (ht : 0 < t)
    (hsum : partTokens ps = t) (hb : ∀ p ∈ ps, r.pot ≤ p.bps ∧ p.bps ≤ r.pot + 80) {q : Sell}
    (h : quoteSellParts t real res ps r = some q) :
    (q.fees.total + markFee m bps q.gross) * BPS < q.gross * 720 + 2 * BPS := by
  have hf : sellFees q.gross t ps r = some q.fees := by
    unfold quoteSellParts at h
    simp only at h
    split at h
    · cases h
    · rename_i f hf
      split at h
      · cases h; exact hf
      · cases h
  have h1 := (sell_fee_range hr ht hsum hb hf).2
  have h2 := mark_cap m bps q.gross
  rw [Nat.add_mul]
  omega

/-- The Light Fee only rises with the hold-time label: holding longer never costs more. -/
theorem exitFee_mono {a b : Nat} (h : a ≤ b) (r : Rates) : exitFeeBps a r ≤ exitFeeBps b r := by
  unfold exitFeeBps; omega

end Lasthand
