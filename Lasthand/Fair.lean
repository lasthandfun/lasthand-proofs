/-
The Hatch's promises to bidders, beyond being paid (Ledger.lean): one price for everyone, whatever the order or block
of their bids, and no wallet buying more than 1.5% of the supply in it.
-/
import Lasthand.Ledger
namespace Lasthand

/-! ### One price for every bidder -/

/-- Every bid gets `⌊b·Q/S⌋` tokens: the same Q/S per lamport for everyone, less under one token of rounding. -/
theorem hatch_one_rate (b : Nat) {S : Nat} (Q : Nat) (hS : 0 < S) :
    hatchTokensOf b S Q * S ≤ b * Q ∧ b * Q < hatchTokensOf b S Q * S + S :=
  ⟨div_mul_le' _ _, lt_div_mul_add _ hS⟩

/-- …and spends `⌈b·U/S⌉` of its bid: the same share of every bid, more by under one lamport of rounding. -/
theorem hatch_one_cost (b : Nat) {S : Nat} (U : Nat) (hS : 0 < S) :
    b * U ≤ hatchUsedOf b S U * S ∧ hatchUsedOf b S U * S < b * U + S :=
  ⟨le_ceilDiv_mul _ hS, ceilDiv_mul_lt _ hS⟩

/-- A bigger bid never gets fewer tokens. -/
theorem hatch_mono {b c : Nat} (S Q : Nat) (h : b ≤ c) : hatchTokensOf b S Q ≤ hatchTokensOf c S Q :=
  Nat.div_le_div_right (Nat.mul_le_mul_right Q h)

/-- Order and timing don't matter: the settle sees only the total, so the same bids in any order (any block, first
second or last) give every bid the same tokens and refund. -/
theorem hatch_order_free (isqrt : Nat → Nat) {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) (b : Nat) :
    ((settleHatch isqrt l₁.sum).map fun o => hatchShare b l₁.sum o.solUsed o.tokens)
      = (settleHatch isqrt l₂.sum).map fun o => hatchShare b l₂.sum o.solUsed o.tokens := by
  rw [List.Perm.sum_nat hp]

/-- In the ledger, a bid's share is a function of its amount alone: two bids of the same size get the same. -/
theorem hatch_same_bid_same_share (s : St) {b c : Bid} (h : b.amount = c.amount) :
    s.share b = s.share c ∧ s.refund b = s.refund c := by
  simp [St.share, St.refund, h]

/-! ### Never below the start price, so the cap holds -/

/-- Selling q tokens in the Hatch costs at least q at the start price, VSOL / SUPPLY. -/
theorem hatchCost_price {q : Nat} (h : q < SUPPLY) : q * VSOL ≤ hatchCost q * SUPPLY := by
  have hc : q * hatchX1 q ≤ hatchCost q * (SUPPLY - q) := le_ceilDiv_mul (q * hatchX1 q) (b := SUPPLY - q) (by omega)
  have h1 : q * VSOL ≤ q * hatchX1 q := Nat.mul_le_mul_left q (hatchX1_ge h)
  have h2 : hatchCost q * (SUPPLY - q) ≤ hatchCost q * SUPPLY := Nat.mul_le_mul_left _ (by omega)
  omega

theorem outcome_tokens {q used : Nat} {o : Outcome} (h : outcome q used = some o) : o.tokens = q ∧ o.solUsed = used := by
  unfold outcome at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- The settle never sells a token below the start price: Q · VSOL ≤ S · SUPPLY. -/
theorem settle_price (isqrt : Nat → Nat) (S : Nat) {o : Outcome} (h : settleHatch isqrt S = some o) :
    o.tokens * VSOL ≤ S * SUPPLY := by
  unfold settleHatch at h
  split at h
  · cases h; simp
  · split at h
    · rename_i _ hge
      obtain ⟨ht, _⟩ := outcome_tokens h
      rw [ht]
      have := hatchCost_price hatch_lt
      have : hatchCost HATCH_TOKENS * SUPPLY ≤ S * SUPPLY := Nat.mul_le_mul_right _ hge
      omega
    · obtain ⟨ht, _⟩ := outcome_tokens h
      rw [ht]
      have hq : backOff S (guess (isqrt (radicand S))) < SUPPLY := by
        refine Nat.lt_of_le_of_lt (backOff_le _ _) (Nat.lt_of_le_of_lt ?_ hatch_lt)
        unfold guess
        exact Nat.le_trans (Nat.min_le_right _ _) (by decide)
      have := hatchCost_price hq
      have : hatchCost (backOff S (guess (isqrt (radicand S)))) * SUPPLY ≤ S * SUPPLY :=
        Nat.mul_le_mul_right _ (backOff_affordable _ _)
      omega

/-- 1.5% of the supply. -/
def HATCH_WALLET_CAP : Nat := SUPPLY * 15 / 1000

/-- MAX_BID is exactly 1.5% of the supply at the start price. -/
theorem maxBid_exact : MAX_BID * SUPPLY = HATCH_WALLET_CAP * VSOL := by decide

/-- A bid of at most MAX_BID, at any price no lower than the start price, gets at most 1.5% of the supply. -/
theorem bid_cap {b S Q : Nat} (hp : Q * VSOL ≤ S * SUPPLY) (hb : b ≤ MAX_BID) :
    hatchTokensOf b S Q ≤ HATCH_WALLET_CAP := by
  rcases Nat.eq_zero_or_pos S with h0 | hS
  · simp [hatchTokensOf, h0]
  · unfold hatchTokensOf
    have h1 := div_mul_le' (b * Q) S
    generalize b * Q / S = x at *
    have h2 : x * S * VSOL ≤ b * Q * VSOL := Nat.mul_le_mul_right _ h1
    have h3 : b * (Q * VSOL) ≤ b * (S * SUPPLY) := Nat.mul_le_mul_left _ hp
    have h4 : x * VSOL * S ≤ b * SUPPLY * S := by
      have := Nat.le_trans h2 (by rw [Nat.mul_assoc]; exact h3)
      simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using this
    have h5 : x * VSOL ≤ b * SUPPLY := Nat.le_of_mul_le_mul_right h4 hS
    have h6 : b * SUPPLY ≤ MAX_BID * SUPPLY := Nat.mul_le_mul_right _ hb
    rw [maxBid_exact] at h6
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h5 h6) (by decide)

/-! ### In every state any history reaches -/

/-- What the ledger keeps about the Hatch's price and its bids. -/
structure HInv (s : St) : Prop where
  price : s.hatchTokens * VSOL ≤ s.hatchSol * SUPPLY
  before : s.settled = false → s.hatchTokens = 0
  capped : ∀ b ∈ s.bids, b.amount ≤ MAX_BID

theorem hinv_launch : HInv St.launch := ⟨by decide, fun _ => rfl, by simp [St.launch]⟩

/-- For steps that leave the Hatch's totals and the bids alone. -/
theorem hinv_of {s s' : St} (h : HInv s) (e1 : s'.hatchTokens = s.hatchTokens) (e2 : s'.hatchSol = s.hatchSol)
    (e3 : s'.settled = s.settled) (e4 : s'.bids = s.bids) : HInv s' :=
  ⟨by rw [e1, e2]; exact h.price, by rw [e1, e3]; exact h.before, by rw [e4]; exact h.capped⟩

theorem hinv_step {s s' : St} (st : Step s s') (h : HInv s) : HInv s' := by
  cases st with
  | bid a hs hc =>
    refine ⟨?_, fun _ => h.before hs, ?_⟩
    · simp only [h.before hs, Nat.zero_mul]; exact Nat.zero_le _
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hc.2
      · exact h.capped b hb
  | raise a pre post b hs hb hc =>
    refine ⟨?_, fun _ => h.before hs, ?_⟩
    · simp only [h.before hs, Nat.zero_mul]; exact Nat.zero_le _
    · intro c hc'
      simp only [List.mem_append, List.mem_cons] at hc'
      rcases hc' with hc' | rfl | hc'
      · exact h.capped c (by rw [hb]; simp [hc'])
      · exact hc.2.2
      · exact h.capped c (by rw [hb]; simp [hc'])
  | settle isqrt o hs ho =>
    refine ⟨settle_price isqrt _ ho, fun hf => (by cases hf), h.capped⟩
  | claim pre post b e pays hs hb =>
    refine ⟨h.price, fun hf => (by simp only at hf; rw [hs] at hf; cases hf), ?_⟩
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact h.capped c (by rw [hb]; simp [hc])
    · exact h.capped b (by rw [hb]; simp)
    · exact h.capped c (by rw [hb]; simp [hc])
  | closeBid pre post b hs hb =>
    refine ⟨h.price, h.before, ?_⟩
    intro c hc
    simp only [List.mem_append] at hc
    exact h.capped c (by rw [hb]; rcases hc with hc | hc <;> simp [hc])
  | closeLast b hs hb => exact ⟨h.price, h.before, by simp [St.dust]⟩
  | buy => exact hinv_of h rfl rfl rfl rfl
  | sell t k rt parts q pre post p n u m isC =>
    cases isC
    · exact hinv_of h rfl rfl rfl rfl
    · exact hinv_of h rfl rfl rfl rfl
  | _ => exact hinv_of h rfl rfl rfl rfl

theorem hinv_reachable {s : St} (h : Steps St.launch s) : HInv s := by
  induction h with
  | refl => exact hinv_launch
  | tail _ st ih => exact hinv_step st ih

/-- No wallet gets more than 1.5% of the supply from the Hatch, in any state any history reaches. (One bid account per
wallet: its PDA is `["hatch", mint, wallet]`, an account check, not in this model.) -/
theorem hatch_wallet_cap {s : St} (h : Steps St.launch s) {b : Bid} (hb : b ∈ s.bids) :
    s.share b ≤ HATCH_WALLET_CAP := by
  have i := hinv_reachable h
  unfold St.share hatchShare
  split
  · exact Nat.zero_le _
  · exact bid_cap i.price (i.capped b hb)

/-- Every bid in any reachable state is in the program's bounds. -/
theorem bids_capped {s : St} (h : Steps St.launch s) : ∀ b ∈ s.bids, b.amount ≤ MAX_BID :=
  (hinv_reachable h).capped

/-! ### No tokens are ever made -/

theorem no_mint_step {s s' : St} (st : Step s s') (i : Inv s) (h : s.vault + s.circ + s.burned ≤ SUPPLY) :
    s'.vault + s'.circ + s'.burned ≤ SUPPLY := by
  have hv := i.vault
  cases st with
  | giftTokens t ht => simp only; omega
  | burnOwn t ht => simp only; omega
  | claim pre post b e pays hs hb =>
    have := tokensDue_le i hs hb
    have := send_in_full i hs hb e
    have := i.paid hs b (by rw [hb]; simp)
    have := vested_le (s.share b) e
    unfold St.tokensDue at *
    simp only
    omega
  | closeLast b hs hb => simp only [St.dust]; omega
  | buy solIn o rt q pre post p n t hs hq =>
    have hlt := buy_tokens i q.net
    rw [← (buy_conserves hq).2.2.1] at hlt
    simp only [St.bought, St.accrue]
    omega
  | sell t k rt parts q pre post p n u m isC hs ht0 htc =>
    generalize s.r.join pre post p n u m = c
    have e : (s.sold t k q c).vault = s.vault + t ∧ (s.sold t k q c).circ = s.circ - t
        ∧ (s.sold t k q c).burned = s.burned := ⟨rfl, rfl, rfl⟩
    have f : (s.sold t k q c).forfeitCreator.vault = (s.sold t k q c).vault
        ∧ (s.sold t k q c).forfeitCreator.circ = (s.sold t k q c).circ
        ∧ (s.sold t k q c).forfeitCreator.burned = (s.sold t k q c).burned := ⟨rfl, rfl, rfl⟩
    cases isC
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]; omega
  | buyback chunk hs hc =>
    have hlt : s.burns chunk < s.reserve := buy_tokens i _
    simp only
    omega
  | _ => simp only; omega

/-- The tokens in the vault, in wallets and burned never add up to more than the supply: no step mints, and the
whole supply starts in the vault with none in any wallet, the creator's included (`St.launch`). That the mint has
no authority left to mint with is Token-2022's, tested in `launch_creates_a_keyless_coin_with_fixed_supply` and
by `formal/diff` at every coin's start. -/
theorem no_mint {s : St} (h : Steps St.launch s) : s.vault + s.circ + s.burned ≤ SUPPLY := by
  induction h with
  | refl => decide
  | tail hs st ih => exact no_mint_step st (inv_reachable hs) ih

/-- At launch nobody holds a token, the creator included: the whole supply is in the vault, on the curve. -/
theorem launch_creator_holds_nothing : St.launch.circ = 0 ∧ St.launch.vault = SUPPLY ∧ St.launch.reserve = SUPPLY :=
  ⟨rfl, rfl, rfl⟩

end Lasthand
