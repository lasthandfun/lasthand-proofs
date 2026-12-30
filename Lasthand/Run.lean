/-
The ledger as a program: `run` plays one real instruction on a state and its positions' buckets. `run_ok` says whatever
it returns was reached by `Step`s, so the theorems hold for it. `Check.lean` plays what the real .so did and compares
every field after every instruction.
-/
import Lasthand.Ledger
import Lasthand.Positions
namespace Lasthand

/-- An executable integer square root (binary, from the top bit). -/
def isqrt (n : Nat) : Nat :=
  (List.range 65).foldl (fun r i => let b := 2 ^ (64 - i); if (r + b) * (r + b) ≤ n then r + b else r) 0

def split? {α : Type} : List α → Nat → Option (List α × α × List α)
  | [], _ => none
  | x :: xs, 0 => some ([], x, xs)
  | x :: xs, i + 1 => match split? xs i with
    | none => none
    | some (pre, y, post) => some (x :: pre, y, post)

theorem split?_eq {α : Type} {l : List α} {i : Nat} {pre post : List α} {x : α} (h : split? l i = some (pre, x, post)) :
    l = pre ++ x :: post := by
  induction l generalizing i pre with
  | nil => simp [split?] at h
  | cons y ys ih =>
    cases i with
    | zero => simp only [split?, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    | succ i =>
      simp only [split?] at h
      split at h
      · cases h
      · rename_i a b c he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [ih he]; rfl

/-! ### Each instruction, as Steps -/

def St.doSettle (s : St) : Option St :=
  if s.settled then some s else
  match settleHatch isqrt s.hatchSol with
  | none => none
  | some o => some { s with realSol := s.realSol + o.curveSol, reserve := s.reserve - o.tokens, r := addToPot s.r o.pot,
                            solLeft := s.solLeft - o.solUsed, hatchUsed := o.solUsed, hatchTokens := o.tokens,
                            tokLeft := o.tokens, settled := true }

/-- An emptied position with nothing owed closes; here it stays in the list, as fresh as a reopened one. -/
def St.tidy (s : St) (i : Nat) : St :=
  match split? s.r.ps i with
  | some (pre, ⟨0, _, 0⟩, post) => { s with r := { s.r with ps := pre ++ ⟨0, 0, 0⟩ :: post } }
  | _ => s

def St.doBuy (s : St) (i solIn o : Nat) (rt : Rates) (n t : Nat) : Option St :=
  match split? s.r.ps i with
  | none => none
  | some (pre, p, post) =>
    match quoteBuyAt solIn s.realSol s.reserve o rt with
    | none => none
    | some q => if s.settled then
        some { s.bought solIn q with r := (s.bought solIn q).r.touched pre post p n t 0 } else none

def St.doSell (s : St) (i t k : Nat) (rt : Rates) (parts : List Part) (n u m : Nat) (isCreator : Bool) : Option St :=
  match split? s.r.ps i with
  | none => none
  | some (pre, p, post) =>
    match quoteSellParts t s.realSol s.reserve parts rt with
    | none => none
    | some q => if s.settled ∧ 0 < t ∧ t ≤ s.circ ∧ k < q.solOut then
        some (if isCreator then (s.sold t k q (s.r.join pre post p n u m)).forfeitCreator
              else s.sold t k q (s.r.join pre post p n u m)) else none

def St.doClaim (s : St) (j elapsed : Nat) : Option St :=
  match split? s.bids j with
  | none => none
  | some (pre, b, post) => if s.settled then
      some { s with
        lamports := s.lamports - (if true then s.refundNow b else 0)
        solLeft := s.solLeft - (if true then s.refundNow b else 0)
        vault := s.vault - s.sendNow b elapsed
        circ := s.circ + s.sendNow b elapsed
        tokLeft := s.tokLeft - s.sendNow b elapsed
        bids := pre ++ ⟨b.amount, b.claimed + s.sendNow b elapsed, b.refunded || true⟩ :: post } else none

def St.doClose (s : St) (j : Nat) : St :=
  match split? s.bids j with
  | none => s
  | some (pre, b, post) =>
    if s.settled ∧ s.share b ≤ b.claimed ∧ b.refunded = true then
      match pre ++ post with
      | [] => ({ s with bids := [] } : St).dust
      | c :: cs => { s with bids := c :: cs }
    else s

def St.doJoin (s : St) (i n t m : Nat) : Option St :=
  match split? s.r.ps i with
  | none => none
  | some (pre, p, post) => some { s with r := s.r.join pre post p n t m }

def St.doRewards (s : St) (i n t : Nat) : Option St :=
  match split? s.r.ps i with
  | none => none
  | some (pre, p, post) => some { s with
      lamports := s.lamports - s.r.paysOut p t,
      r := { s.r.touched pre post p n t 0 with pot := s.r.pot - s.r.paysOut p t, ps := pre ++ ⟨n, s.r.rpt, 0⟩ :: post } }

def St.doSync (s : St) (i n t : Nat) (own : Bool) : Option St :=
  match split? s.r.ps i with
  | none => none
  | some (pre, p, post) => some { s with
      lamports := s.lamports - s.r.tip p t own,
      r := { s.r.touched pre post p n t (s.r.tip p t own) with pot := s.r.pot - s.r.tip p t own } }

def St.doBuyback (s : St) (elapsed : Nat) : Option St :=
  let chunk := min s.r.buyback (buybackCap s.realSol elapsed)
  if s.settled ∧ BUYBACK_MIN_CHUNK ≤ chunk then some { s with
    lamports := s.lamports - buybackTip chunk, realSol := s.realSol + (chunk - buybackTip chunk),
    reserve := s.reserve - s.burns chunk, vault := s.vault - s.burns chunk, burned := s.burned + s.burns chunk,
    r := { s.r with pot := s.r.pot - chunk, buyback := s.r.buyback - chunk } } else none

theorem doSettle_ok {s s' : St} (h : s.doSettle = some s') : Steps s s' := by
  unfold St.doSettle at h
  split at h
  · cases h; exact .refl _
  · rename_i hs
    split at h
    · cases h
    · rename_i o ho
      cases h
      exact .one (.settle s isqrt o (by simpa using hs) ho)

theorem tidy_ok (s : St) (i : Nat) : Steps s (s.tidy i) := by
  unfold St.tidy
  split
  · rename_i pre d post he
    exact .one (.reopenPos s pre post d (split?_eq he))
  · exact .refl _

theorem doBuy_ok {s s' : St} {i a o : Nat} {rt : Rates} {n t : Nat} (h : s.doBuy i a o rt n t = some s') :
    Steps s s' := by
  unfold St.doBuy at h
  split at h
  · cases h
  · rename_i pre p post he
    split at h
    · cases h
    · rename_i q hq
      split at h
      · rename_i hs
        cases h
        exact .one (.buy s a o rt q pre post p n t hs hq (split?_eq he))
      · cases h

theorem doSell_ok {s s' : St} {i t k : Nat} {rt : Rates} {ps : List Part} {n u m : Nat} {c : Bool}
    (h : s.doSell i t k rt ps n u m c = some s') : Steps s s' := by
  unfold St.doSell at h
  split at h
  · cases h
  · rename_i pre p post he
    split at h
    · cases h
    · rename_i q hq
      split at h
      · rename_i hs
        cases h
        exact .one (.sell s t k rt ps q pre post p n u m c hs.1 hs.2.1 hs.2.2.1 hq hs.2.2.2 (split?_eq he))
      · cases h

theorem doClaim_ok {s s' : St} {j e : Nat} (h : s.doClaim j e = some s') : Steps s s' := by
  unfold St.doClaim at h
  split at h
  · cases h
  · rename_i pre b post he
    split at h
    · rename_i hs
      cases h
      exact .one (.claim s pre post b e true hs (split?_eq he))
    · cases h

theorem doClose_ok (s : St) (j : Nat) : Steps s (s.doClose j) := by
  unfold St.doClose
  split
  · exact .refl _
  · rename_i pre b post he
    have hb := split?_eq he
    split
    · rename_i hc
      split
      · rename_i hn
        have hp : pre = [] := (List.append_eq_nil_iff.1 hn).1
        have hq : post = [] := (List.append_eq_nil_iff.1 hn).2
        subst hp; subst hq
        exact .one (.closeLast s b hc.1 hb hc.2.1 hc.2.2)
      · rename_i c cs hn
        have := Step.closeBid s pre post b hc.1 hb hc.2.1 hc.2.2 (by rw [hn]; simp)
        rw [hn] at this
        exact .one this
    · exact .refl _

theorem doJoin_ok {s s' : St} {i n t m : Nat} (h : s.doJoin i n t m = some s') : Steps s s' := by
  unfold St.doJoin at h
  split at h
  · cases h
  · rename_i pre p post he
    cases h
    exact .one (.joinPos s pre post p n t m (split?_eq he))

theorem doRewards_ok {s s' : St} {i n t : Nat} (h : s.doRewards i n t = some s') : Steps s s' := by
  unfold St.doRewards at h
  split at h
  · cases h
  · rename_i pre p post he
    cases h
    exact .one (.claimRewards s pre post p n t (split?_eq he))

theorem doSync_ok {s s' : St} {i n t : Nat} {own : Bool} (h : s.doSync i n t own = some s') : Steps s s' := by
  unfold St.doSync at h
  split at h
  · cases h
  · rename_i pre p post he
    cases h
    exact .one (.sync s pre post p n t own (split?_eq he))

theorem doBuyback_ok {s s' : St} {e : Nat} (h : s.doBuyback e = some s') : Steps s s' := by
  unfold St.doBuyback at h
  simp only at h
  split at h
  · rename_i hs
    cases h
    exact .one (.buyback s _ hs.1 (Nat.min_le_left ..))
  · cases h

def St.tidyIf (s : St) (left i : Nat) : St := if left = 0 then s.tidy i else s

theorem tidyIf_ok (s : St) (left i : Nat) : Steps s (s.tidyIf left i) := by
  unfold St.tidyIf
  split
  · exact tidy_ok s i
  · exact .refl _

/-! ### Whole instructions, with the positions' buckets -/

structure World where
  st : St
  bk : List Buckets

inductive Op
  | nothing
  | gift (n : Nat)
  | bid (a : Nat)
  | raise (j a : Nat)
  | settle
  | claim (j i elapsed bal : Nat) (now at_ : Int)
  | buy (i solIn : Nat) (rt : Rates) (secs bal : Nat) (now : Int)
  | sell (i t : Nat) (rt : Rates) (bal : Nat) (now : Int) (markBps : Nat) (isCreator : Bool)
  | collect
  | creator
  | rewards (i bal : Nat) (now : Int)
  | sync (i : Nat) (own : Bool) (bal : Nat) (now : Int)
  | buyback (elapsed : Nat)

/-- The buckets of a closed position start over. -/
def tidyB (b : Buckets) (st : St) (i : Nat) : Buckets :=
  match st.r.ps[i]? with
  | some p => if b.tokens = 0 ∧ p.owed = 0 then {} else b
  | none => b

def World.run (w : World) : Op → Option World
  | .nothing => some w
  | .gift n => some { w with st := { w.st with lamports := w.st.lamports + n } }
  | .bid a => if w.st.settled = false ∧ MIN_BID ≤ a ∧ a ≤ MAX_BID then
      some { w with st := { w.st with lamports := w.st.lamports + a, hatchSol := w.st.hatchSol + a,
                                      solLeft := w.st.solLeft + a, bids := ⟨a, 0, false⟩ :: w.st.bids } } else none
  | .raise j a => match split? w.st.bids j with
    | none => none
    | some (pre, b, post) => if w.st.settled = false ∧ 0 < a ∧ MIN_BID ≤ b.amount + a ∧ b.amount + a ≤ MAX_BID then
        some { w with st := { w.st with lamports := w.st.lamports + a, hatchSol := w.st.hatchSol + a,
                                        solLeft := w.st.solLeft + a,
                                        bids := pre ++ { b with amount := b.amount + a } :: post } } else none
  | .settle => w.st.doSettle.map fun s => { w with st := s }
  | .claim j i e bal now at_ =>
    match w.st.doSettle, w.bk[i]? with
    | some s0, some b =>
      match s0.bids[j]? with
      | none => none
      | some bid =>
        let send := s0.sendNow bid e
        let share := s0.share bid
        match s0.doClaim j e with
        | none => none
        | some s1 =>
          let s2 := s1.doClose j
          if send = 0 then some { w with st := s2 } else
          let b1 := refresh b bal now
          let cost := (bid.amount - s0.refund bid) * send / max share 1
          let b2 := addTokens b1 send cost at_ now
          (s2.doJoin i b1.patient.tokens (trimTook b bal now) b2.patient.tokens).map fun s3 =>
            ⟨s3, w.bk.set i b2⟩
    | _, _ => none
  | .buy i a rt secs bal now =>
    match w.st.doSettle, w.bk[i]? with
    | some s0, some b =>
      let b1 := refresh b bal now
      match quoteBuyAt a s0.realSol s0.reserve (openFeeBps secs) rt with
      | none => none
      | some q =>
        (s0.doBuy i a (openFeeBps secs) rt b1.patient.tokens (trimTook b bal now)).map fun s1 =>
          ⟨s1, w.bk.set i (addTokens b1 q.tokensOut q.net now now)⟩
    | _, _ => none
  | .sell i t rt bal now markBps isCreator =>
    match w.st.doSettle, w.bk[i]? with
    | some s0, some b =>
      let b1 := refresh b bal now
      let plan := planSell b1 bal t now
      let b2 := applySell b1 plan
      (s0.doSell i t (markFee true markBps (sellOut t (VSOL + s0.realSol) s0.reserve)) rt (plan.parts rt) b1.patient.tokens (trimTook b bal now)
          b2.patient.tokens isCreator).map fun s1 => ⟨s1.tidyIf b2.tokens i, w.bk.set i (tidyB b2 s1 i)⟩
    | _, _ => none
  | .collect => some { w with st := { w.st with lamports := w.st.lamports - (w.st.platform + w.st.keeper),
                                                platform := w.st.platform - w.st.platform,
                                                keeper := w.st.keeper - w.st.keeper } }
  | .creator => some { w with st := { w.st with lamports := w.st.lamports - w.st.creator,
                                                creator := w.st.creator - w.st.creator } }
  | .rewards i bal now =>
    match w.bk[i]? with
    | none => none
    | some b =>
      let b1 := refresh b bal now
      (w.st.doRewards i b1.patient.tokens (trimTook b bal now)).map fun s1 =>
        ⟨s1.tidyIf b1.tokens i, w.bk.set i (tidyB b1 s1 i)⟩
  | .sync i own bal now =>
    match w.bk[i]? with
    | none => none
    | some b =>
      let b1 := refresh b bal now
      (w.st.doSync i b1.patient.tokens (trimTook b bal now) own).map fun s1 =>
        ⟨s1.tidyIf b1.tokens i, w.bk.set i (tidyB b1 s1 i)⟩
  | .buyback e => (w.st.doBuyback e).map fun s => { w with st := s }

/-- Whatever `run` returns was reached by `Step`s: the theorems about `Step` are about it. -/
theorem run_ok {w w' : World} {op : Op} (h : w.run op = some w') : Steps w.st w'.st := by
  cases op with
  | nothing => rw [← Option.some.inj h]; exact .refl _
  | gift n => rw [← Option.some.inj h]; exact .one (.gift w.st n)
  | bid a =>
    simp only [World.run] at h
    split at h
    · rename_i hs; cases h; exact .one (.bid _ a hs.1 hs.2)
    · cases h
  | raise j a =>
    simp only [World.run] at h
    split at h
    · cases h
    · rename_i pre b post he
      split at h
      · rename_i hs; cases h; exact .one (.raise _ a pre post b hs.1 (split?_eq he) hs.2)
      · cases h
  | settle =>
    simp only [World.run, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    exact doSettle_ok hs
  | claim j i e bal now at_ =>
    simp only [World.run] at h
    split at h
    · rename_i s0 b h0 _
      have a0 := doSettle_ok h0
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i s1 h1
          have a1 := a0.trans (doClaim_ok h1)
          have a2 := a1.trans (doClose_ok s1 j)
          split at h
          · cases h; exact a2
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨s3, h3, rfl⟩ := h
            exact a2.trans (doJoin_ok h3)
    · cases h
  | buy i a rt secs bal now =>
    simp only [World.run] at h
    split at h
    · rename_i s0 b h0 _
      split at h
      · cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨s1, h1, rfl⟩ := h
        exact (doSettle_ok h0).trans (doBuy_ok h1)
    · cases h
  | sell i t rt bal now mk c =>
    simp only [World.run] at h
    split at h
    · rename_i s0 b h0 _
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨s1, h1, e⟩ := h
      have a1 := (doSettle_ok h0).trans (doSell_ok h1)
      have e2 := congrArg World.st e
      clear h1 h0 e
      dsimp only at e2
      rw [← e2]
      exact Steps.trans a1 (tidyIf_ok s1 _ i)
    · cases h
  | collect =>
    have e := Option.some.inj h
    rw [← e]
    exact .one (.collect w.st w.st.platform w.st.keeper (Nat.le_refl _) (Nat.le_refl _))
  | creator =>
    have e := Option.some.inj h
    rw [← e]
    exact .one (.claimCreator w.st w.st.creator (Nat.le_refl _))
  | rewards i bal now =>
    simp only [World.run] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨s1, h1, rfl⟩ := h
      exact (doRewards_ok h1).trans (tidyIf_ok ..)
  | sync i own bal now =>
    simp only [World.run] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨s1, h1, rfl⟩ := h
      exact (doSync_ok h1).trans (tidyIf_ok ..)
  | buyback e =>
    simp only [World.run, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    exact doBuyback_ok hs

end Lasthand
