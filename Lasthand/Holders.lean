/-
A holder's side: where a holder can lose money, and how much. The ledger (Ledger.lean) proves the coin never owes more
than it holds; this file is about each holder: what they keep, what they can lose and to whom, and the worked numbers
for the cases where they do.
-/
import Lasthand.Ledger
namespace Lasthand

/-! ### Patience rewards: kept by holding, selling or claiming; lost by moving tokens out -/

/-- A position whose patient tokens are all still in the wallet forfeits nothing. That's every buy and every sell: both
settle the position against the balance before their own tokens move (trade.rs). -/
theorem hold_never_forfeits (c : R) (p : Pos) : forfeit c p 0 = 0 := by
  simp [forfeit, forfeitShare]

/-- Moving tokens out of the wallet (a transfer, or a sale on another DEX) forfeits that share of everything the
position is owed, **including what it earned before**, once anyone syncs it. The trim takes patient tokens first. -/
theorem move_out_forfeits (c : R) (p : Pos) (t : Nat) (h : 0 < p.patient) :
    forfeit c p t = (settlePos c.rpt p).owed * min t p.patient / p.patient := by
  simp [forfeit, forfeitShare, Nat.pos_iff_ne_zero.1 h]

/-- Moving all patient tokens out forfeits every unclaimed lamport of rewards. -/
theorem move_all_forfeits_all (c : R) (p : Pos) (t : Nat) (h : 0 < p.patient) (ht : p.patient ≤ t) :
    forfeit c p t = (settlePos c.rpt p).owed := by
  rw [move_out_forfeits c p t h, Nat.min_eq_right ht, Nat.mul_div_cancel _ h]

/-- Claiming just before moving tokens loses nothing: a claimed position owes nothing to forfeit. -/
theorem claim_first_keeps (c : R) (p : Pos) (t : Nat) (ho : p.owed = 0) (hd : p.debt = c.rpt) : forfeit c p t = 0 := by
  simp [forfeit, forfeitShare, settlePos, ho, hd]

/-! ### Worked numbers: an honest holder diluted until a sync

Two positions of 100 patient tokens each. A's have left the wallet, but nobody has synced A yet. 1,000 lamports of
holder rewards come in. -/

def demoA : Pos := ⟨100, 0, 0⟩
def demoB : Pos := ⟨100, 0, 0⟩
def demo : R := ⟨1000, 0, 200, 0, [demoA, demoB]⟩

/-- Until A is synced, B earns 500, not the 1,000 it would with A gone: the missing tokens dilute it. -/
example : (settlePos (distribute demo 1000).rpt demoB).owed = 500 := by decide

/-- A sync then takes A's 500 back. -/
example : forfeit (distribute demo 1000) demoA 100 = 500 := by decide

/-- The syncer keeps 10%; 450 goes to who's patient, now B alone: B ends on 950. Honest holders lose at most the tip,
**if the sync comes before the tokens come back**. If they come back first, the program can't tell they left, and B
keeps 500 (docs/notes/25 "Limits"; the keeper syncs a wallet whose balance fell, on its next pass). -/
example :
    let c1 := distribute demo 1000
    let tip := forfeit c1 demoA 100 * SYNC_TIP_BPS / BPS
    let c2 := distribute { c1 with elig := 100 } (forfeit c1 demoA 100 - tip)
    tip = 50 ∧ (settlePos c2.rpt demoB).owed = 950 := by decide

/-! ### Trading: what a round trip can cost -/

/-- The curve alone gives back what a buy put in, less at most 1 lamport, when the sell comes right after (while the
pool's SOL side is under its token side, as it always is here: tens of SOL against 10¹⁵ units). Anything more a round
trip loses is fees, bounded in Fees.lean, or other people's trades in between. -/
theorem round_trip_back {n x y : Nat} (hx : 0 < x) (hy : 0 < y) (hxy : x + n ≤ y) :
    n ≤ sellOut (buyOut n x y) (x + n) (y - buyOut n x y) + 1 := by
  have hlt := buyOut_lt (n := n) hx hy
  have e : y - buyOut n x y + buyOut n x y = y := by omega
  unfold sellOut
  rw [e]
  have ha : 0 < x + n := by omega
  -- t·a > n·y − a, with t the tokens bought and a = x + n
  have h1 : n * y < buyOut n x y * (x + n) + (x + n) := lt_div_mul_add (n * y) ha
  -- t·a < (q + 1)·y, with q the lamports back
  have h2 : buyOut n x y * (x + n) < buyOut n x y * (x + n) / y * y + y := lt_div_mul_add _ hy
  generalize buyOut n x y * (x + n) / y = q at h2 ⊢
  have h3 : n * y < (q + 2) * y := by rw [Nat.add_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right h3
  omega

/-- What a sell of dust gets: nothing, and the program refuses a sell that pays 0. At the opening price that's any
sell of under 7,693 units (0.0077 tokens), worth under a lamport. -/
example : sellOut 7692 VSOL SUPPLY = 0 ∧ sellOut 7693 VSOL SUPPLY = 1 := by decide

end Lasthand
