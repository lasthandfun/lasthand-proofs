/- positions.rs: what a position holds, how it ages, and what a sell takes from it. -/
import Lasthand.Fees
namespace Lasthand

def RECENT_SECS : Int := 21600
def PATIENT_SECS : Int := 86400

/-- One bucket: tokens, their cost, their average and newest times. -/
structure Bucket where
  tokens : Nat := 0
  cost : Nat := 0
  since : Int := 0
  newest : Int := 0
deriving Repr, DecidableEq

structure Buckets where
  recent : Bucket := {}
  aged : Bucket := {}
  patient : Bucket := {}   -- `newest` isn't kept for patient tokens (0)
deriving Repr, DecidableEq

def Buckets.tokens (b : Buckets) : Nat := b.recent.tokens + b.aged.tokens + b.patient.tokens

/-- `merge_newest`. -/
def Bucket.add (b : Bucket) (n c : Nat) (since newest : Int) : Bucket :=
  ⟨b.tokens + n, b.cost + c,
   if b.tokens = 0 then since else Int.tdiv (b.since * b.tokens + since * n) ((b.tokens + n : Nat) : Int),
   if b.tokens = 0 then newest else max b.newest newest⟩

/-- `merge` into the patient bucket, which keeps no newest. -/
def Bucket.addPatient (b : Bucket) (n c : Nat) (since : Int) : Bucket :=
  { b.add n c since 0 with newest := 0 }

def Bucket.takes (b : Bucket) (n : Nat) : Bucket :=
  if n = 0 ∨ b.tokens = 0 then b else { b with tokens := b.tokens - n, cost := b.cost - b.cost * n / b.tokens }

def rollAged (b : Buckets) (now : Int) : Buckets :=
  if 0 < b.aged.tokens ∧ now - b.aged.newest ≥ PATIENT_SECS then
    { b with patient := b.patient.addPatient b.aged.tokens b.aged.cost b.aged.since, aged := {} }
  else b

def rollRecent (b : Buckets) (now : Int) : Buckets :=
  if 0 < b.recent.tokens ∧ now - b.recent.newest ≥ RECENT_SECS
      ∧ ¬(0 < b.aged.tokens ∧ b.aged.newest < b.recent.newest) then
    { b with aged := b.aged.add b.recent.tokens b.recent.cost b.recent.since b.recent.newest, recent := {} }
  else b

def rolled (b : Buckets) (now : Int) : Buckets := rollAged (rollRecent (rollAged b now) now) now

/-- The trim to `balance`: patient first, then aged, then recent. -/
def trimmed (b : Buckets) (balance : Nat) : Buckets :=
  let excess := b.tokens - balance
  let p := min excess b.patient.tokens
  let a := min (excess - p) b.aged.tokens
  ⟨b.recent.takes (excess - p - a), b.aged.takes a, b.patient.takes p⟩

def refresh (b : Buckets) (balance : Nat) (now : Int) : Buckets := trimmed (rolled b now) balance
/-- What `refresh` returns: patient tokens the trim took. -/
def trimTook (b : Buckets) (balance : Nat) (now : Int) : Nat :=
  min ((rolled b now).tokens - balance) (rolled b now).patient.tokens

/-- `add_tokens`. -/
def addTokens (b : Buckets) (n c : Nat) (at_ now : Int) : Buckets :=
  if now - at_ ≥ PATIENT_SECS then { b with patient := b.patient.addPatient n c at_ }
  else if now - at_ ≥ RECENT_SECS then { b with aged := b.aged.add n c at_ at_ }
  else { b with recent := b.recent.add n c at_ at_ }

/-- `hold_label`. -/
def holdLabel (s : Int) : Nat :=
  if s < 600 then 100 else if s < 3600 then 80 else if s < 21600 then 50 else if s < 72000 then 25 else 0

structure Plan where
  recent : Nat
  recentLabel : Nat
  aged : Nat
  agedLabel : Nat
  patient : Nat
  patientLabel : Nat
  unlabelled : Nat
deriving Repr, DecidableEq

/-- `plan_sell`. -/
def planSell (b : Buckets) (balance t : Nat) (now : Int) : Plan :=
  let transferred := balance - b.tokens
  let waiting := 0 < b.recent.tokens ∧ now - b.recent.newest ≥ RECENT_SECS
  let recent := if waiting then min (t - min t transferred) b.recent.tokens else min t b.recent.tokens
  let unl := if waiting then min t transferred else min (t - recent) transferred
  let aged := min (t - recent - unl) b.aged.tokens
  let patient := min (t - recent - unl - aged) b.patient.tokens
  ⟨recent, if 0 < recent then holdLabel (now - b.recent.newest) else 0,
   aged, if 0 < aged then holdLabel (now - b.aged.newest) else 0,
   patient, if 0 < patient then holdLabel (now - b.patient.since) else 0,
   t - recent - aged - patient⟩

def Plan.parts (p : Plan) (r : Rates) : List Part :=
  [⟨p.recent, exitFeeBps p.recentLabel r⟩, ⟨p.aged, exitFeeBps p.agedLabel r⟩,
   ⟨p.patient, exitFeeBps p.patientLabel r⟩, ⟨p.unlabelled, transferredFeeBps r⟩]

def applySell (b : Buckets) (p : Plan) : Buckets :=
  ⟨b.recent.takes p.recent, b.aged.takes p.aged, b.patient.takes p.patient⟩

/-! ### Counting -/

theorem takes_tokens (b : Bucket) (n : Nat) (h : n ≤ b.tokens) : (b.takes n).tokens = b.tokens - n := by
  unfold Bucket.takes
  split
  · omega
  · rfl

theorem rollAged_tokens (b : Buckets) (now : Int) : (rollAged b now).tokens = b.tokens := by
  unfold rollAged
  split
  · simp only [Buckets.tokens, Bucket.addPatient, Bucket.add]; omega
  · rfl

theorem rollRecent_tokens (b : Buckets) (now : Int) : (rollRecent b now).tokens = b.tokens := by
  unfold rollRecent
  split
  · simp only [Buckets.tokens, Bucket.add]; omega
  · rfl

/-- Ageing moves tokens between buckets and never makes or loses any. -/
theorem rolled_tokens (b : Buckets) (now : Int) : (rolled b now).tokens = b.tokens := by
  unfold rolled
  rw [rollAged_tokens, rollRecent_tokens, rollAged_tokens]

/-- A refreshed position holds what the wallet holds, or less: tokens that left are gone from it. -/
theorem refresh_tokens (b : Buckets) (balance : Nat) (now : Int) :
    (refresh b balance now).tokens = min b.tokens balance := by
  have h := rolled_tokens b now
  unfold refresh trimmed
  simp only
  generalize hc : rolled b now = c at *
  unfold Buckets.tokens at *
  rw [takes_tokens, takes_tokens, takes_tokens] <;> omega

/-- The patient tokens the trim took are ones that were there. -/
theorem trimTook_le (b : Buckets) (balance : Nat) (now : Int) :
    trimTook b balance now ≤ (rolled b now).patient.tokens := Nat.min_le_right ..

theorem holdLabel_le (s : Int) : holdLabel s ≤ 100 := by
  unfold holdLabel; repeat (first | split | omega)

/-- The longer the hold, the lower the label, so the lower the fee. -/
theorem holdLabel_anti {a b : Int} (h : a ≤ b) : holdLabel b ≤ holdLabel a := by
  unfold holdLabel; repeat (first | split | omega)

/-- A sell's parts are exactly the tokens sold. -/
theorem plan_total (b : Buckets) (balance t : Nat) (now : Int) (r : Rates) :
    partTokens ((planSell b balance t now).parts r) = t := by
  unfold planSell Plan.parts partTokens
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split <;> omega

/-- …each at a rate between the tier's and 0.8% above it. -/
theorem plan_rates (b : Buckets) (balance t : Nat) (now : Int) (r : Rates) :
    ∀ p ∈ (planSell b balance t now).parts r, r.pot ≤ p.bps ∧ p.bps ≤ r.pot + 80 := by
  intro p hp
  have lab : ∀ (c : Prop) [Decidable c] (s : Int), (if c then holdLabel s else 0) ≤ 100 := by
    intro c _ s
    split
    · exact holdLabel_le s
    · omega
  unfold planSell Plan.parts at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact exitFee_range _ (lab _ _) r
  · exact exitFee_range _ (lab _ _) r
  · exact exitFee_range _ (lab _ _) r
  · exact transferred_range r

/-- No part takes more than its bucket has. -/
theorem plan_fits (b : Buckets) (balance t : Nat) (now : Int) :
    (planSell b balance t now).recent ≤ b.recent.tokens ∧ (planSell b balance t now).aged ≤ b.aged.tokens
      ∧ (planSell b balance t now).patient ≤ b.patient.tokens := by
  unfold planSell
  simp only
  refine ⟨?_, Nat.min_le_right .., Nat.min_le_right ..⟩
  split <;> exact Nat.min_le_right ..

/-- After a sell of tokens the wallet has, the position again holds no more than the wallet does: one token can't
stand in two positions at once for longer than it takes to touch one. -/
theorem sold_le_balance (b : Buckets) (balance t : Nat) (now : Int) (hb : b.tokens ≤ balance) (ht : t ≤ balance) :
    (applySell b (planSell b balance t now)).tokens ≤ balance - t := by
  have ⟨h1, h2, h3⟩ := plan_fits b balance t now
  unfold applySell
  simp only [Buckets.tokens]
  rw [takes_tokens _ _ h1, takes_tokens _ _ h2, takes_tokens _ _ h3]
  unfold planSell Buckets.tokens at *
  simp only at *
  split <;> omega

/-- So a sell of tokens the wallet has is always quoted: no mix of buckets makes it fail on the fees. -/
theorem honest_sell_quoted (b : Buckets) (balance t : Nat) (now : Int) (real res : Nat) {r : Rates} (hr : r ∈ tiers)
    (ht : 0 < t) : ∃ q, quoteSellParts t real res ((planSell b balance t now).parts r) r = some q :=
  (quoteSell_some hr ht (plan_total b balance t now r) (plan_rates b balance t now r)).imp fun _ h => h.1

/-! ### 24 hours -/

/-- When the tokens in each bucket came in (through the pool or the Hatch). -/
structure Times where
  recent : List Int := []
  aged : List Int := []
  patient : List Int := []

/-- The newest is the newest, and every patient token is 24 h old by `now`. -/
structure Old (b : Buckets) (t : Times) (now : Int) : Prop where
  recent : ∀ x ∈ t.recent, 0 < b.recent.tokens → x ≤ b.recent.newest
  aged : ∀ x ∈ t.aged, 0 < b.aged.tokens → x ≤ b.aged.newest
  patient : ∀ x ∈ t.patient, now - x ≥ PATIENT_SECS

/-- Where the tokens' times go when a bucket takes in others: an empty bucket starts over. -/
def joinTimes (tokens : Nat) (old new : List Int) : List Int := if tokens = 0 then new else old ++ new

theorem add_newest {b : Bucket} {n c : Nat} {s w : Int} {old new : List Int}
    (ho : ∀ x ∈ old, 0 < b.tokens → x ≤ b.newest) (hn : ∀ x ∈ new, x ≤ w) :
    ∀ x ∈ joinTimes b.tokens old new, x ≤ (b.add n c s w).newest := by
  intro x hx
  unfold joinTimes at hx
  unfold Bucket.add
  simp only
  by_cases h0 : b.tokens = 0
  · simp only [h0, ite_true] at hx ⊢
    exact hn x hx
  · simp only [h0, ite_false] at hx ⊢
    rcases List.mem_append.1 hx with h | h
    · have := ho x h (by omega); omega
    · have := hn x h; omega

/-- The times follow the tokens, exactly: nothing is dropped except with an emptied bucket. -/
def rollAgedT (b : Buckets) (t : Times) (now : Int) : Times :=
  if 0 < b.aged.tokens ∧ now - b.aged.newest ≥ PATIENT_SECS then ⟨t.recent, [], t.patient ++ t.aged⟩ else t

def rollRecentT (b : Buckets) (t : Times) (now : Int) : Times :=
  if 0 < b.recent.tokens ∧ now - b.recent.newest ≥ RECENT_SECS
      ∧ ¬(0 < b.aged.tokens ∧ b.aged.newest < b.recent.newest) then
    ⟨[], joinTimes b.aged.tokens t.aged t.recent, t.patient⟩
  else t

def rolledT (b : Buckets) (t : Times) (now : Int) : Times :=
  rollAgedT (rollRecent (rollAged b now) now) (rollRecentT (rollAged b now) (rollAgedT b t now) now) now

def addTokensT (b : Buckets) (t : Times) (at_ now : Int) : Times :=
  if now - at_ ≥ PATIENT_SECS then { t with patient := at_ :: t.patient }
  else if now - at_ ≥ RECENT_SECS then { t with aged := joinTimes b.aged.tokens t.aged [at_] }
  else { t with recent := joinTimes b.recent.tokens t.recent [at_] }

theorem rollAged_old {b : Buckets} {t : Times} {now : Int} (h : Old b t now) :
    Old (rollAged b now) (rollAgedT b t now) now := by
  unfold rollAged rollAgedT
  split
  · rename_i hc
    refine ⟨h.recent, by simp, ?_⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.patient x hx
    · have := h.aged x hx hc.1
      have := hc.2
      omega
  · exact h

theorem rollRecent_old {b : Buckets} {t : Times} {now : Int} (h : Old b t now) :
    Old (rollRecent b now) (rollRecentT b t now) now := by
  unfold rollRecent rollRecentT
  split
  · rename_i hc
    refine ⟨by simp, ?_, h.patient⟩
    intro x hx _
    exact add_newest h.aged (fun y hy => h.recent y hy hc.1) x hx
  · exact h

theorem takes_newest (b : Bucket) (n : Nat) : (b.takes n).newest = b.newest := by
  unfold Bucket.takes; split <;> rfl
theorem takes_pos (b : Bucket) (n : Nat) : 0 < (b.takes n).tokens → 0 < b.tokens := by
  unfold Bucket.takes; split
  · exact id
  · simp only; omega

theorem taken_old {b : Buckets} {t : Times} {now : Int} (h : Old b t now) (r a p : Nat) :
    Old ⟨b.recent.takes r, b.aged.takes a, b.patient.takes p⟩ t now := by
  refine ⟨?_, ?_, h.patient⟩
  · intro x hx hp
    rw [takes_newest]; exact h.recent x hx (takes_pos _ _ hp)
  · intro x hx hp
    rw [takes_newest]; exact h.aged x hx (takes_pos _ _ hp)

/-- No token becomes patient before it has been held 24 hours, however positions are rolled, trimmed, added to or sold
from, and by whom: every step keeps `Old`, whose last part says it. -/
theorem refresh_old {b : Buckets} {t : Times} {now : Int} (h : Old b t now) (balance : Nat) :
    Old (refresh b balance now) (rolledT b t now) now :=
  taken_old (rollAged_old (rollRecent_old (rollAged_old h))) _ _ _

theorem applySell_old {b : Buckets} {t : Times} {now : Int} (h : Old b t now) (p : Plan) :
    Old (applySell b p) t now := taken_old h _ _ _

theorem addTokens_old {b : Buckets} {t : Times} {at_ now : Int} (h : Old b t now) (n c : Nat) :
    Old (addTokens b n c at_ now) (addTokensT b t at_ now) now := by
  unfold addTokens addTokensT
  split
  · rename_i hp
    refine ⟨h.recent, h.aged, ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hp
    · exact h.patient x hx
  · split
    · refine ⟨h.recent, ?_, h.patient⟩
      intro x hx _
      exact add_newest h.aged (by simp) x hx
    · refine ⟨?_, h.aged, h.patient⟩
      intro x hx _
      exact add_newest h.recent (by simp) x hx

/-- Time passing only makes tokens older. -/
theorem later_old {b : Buckets} {t : Times} {now later : Int} (h : Old b t now) (hl : now ≤ later) :
    Old b t later := ⟨h.recent, h.aged, fun x hx => by have := h.patient x hx; omega⟩

theorem empty_old (now : Int) : Old {} {} now := ⟨by simp, by simp, by simp⟩

theorem rollAgedT_kept {b : Buckets} {t : Times} {now : Int} {x : Int}
    (h : x ∈ t.recent ∨ x ∈ t.aged ∨ x ∈ t.patient) :
    x ∈ (rollAgedT b t now).recent ∨ x ∈ (rollAgedT b t now).aged ∨ x ∈ (rollAgedT b t now).patient := by
  unfold rollAgedT
  split
  · simp only [List.mem_append, List.not_mem_nil, false_or]
    rcases h with h | h | h <;> simp [h]
  · exact h

/-- …and the times aren't lost on the way: rolling recent into an aged bucket that holds tokens keeps both's. -/
theorem rollRecentT_kept {b : Buckets} {t : Times} {now : Int} {x : Int} (ha : b.aged.tokens = 0 → t.aged = [])
    (h : x ∈ t.recent ∨ x ∈ t.aged ∨ x ∈ t.patient) :
    x ∈ (rollRecentT b t now).recent ∨ x ∈ (rollRecentT b t now).aged ∨ x ∈ (rollRecentT b t now).patient := by
  unfold rollRecentT joinTimes
  split
  · simp only [List.not_mem_nil, false_or]
    split
    · rename_i h0
      rw [ha h0] at h
      rcases h with h | h | h
      · simp [h]
      · cases h
      · simp [h]
    · rcases h with h | h | h <;> simp [h]
  · exact h

end Lasthand
