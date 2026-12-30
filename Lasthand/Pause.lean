/-
The config authority's capped powers (update_config.rs, `Config::pause_now`, initialize_config.rs; notes 39, 45):
a full pause (nobody can sell, claim or get a refund) lasts at most 72 h, the next can't start until 24 h after the last
one ended, it can always be lifted, and the launch fee and the mark fee stay under their caps.

The model keeps what the program keeps (`pause`, `pause_until`, `launch_fee`, `mark_fee_bps`) and, as ghosts, the time
of the last instruction, when the current full pause started, how many there have been, and the last moment one was in
force. `formal/diff pause` plays the real .so's updates and `Check.lean` runs them through these functions: the same
accepted, the same refused, the same config, the same level in force at the times probed.

Assumed, not checked: the clock never goes back, it's past 1970, and far from i64's end (the Rust's
`saturating_add`). Who signs (the authority, a 2-of-3 multisig on mainnet) is an account check. The other fields an
update can set (authority, scorer, platform, keeper) move no funds and have no bounds to prove; `other` stands for them.
-/
namespace Lasthand

def PAUSE_INFLOWS : Nat := 2
def PAUSE_ALL : Nat := 3
def MAX_PAUSE_ALL_SECS : Int := 72 * 3600
def PAUSE_EXIT_WINDOW_SECS : Int := 24 * 3600
def MAX_LAUNCH_FEE : Nat := 100000000
def MAX_MARK_FEE : Nat := 200

structure Cfg where
  pause : Nat
  pauseUntil : Int
  launchFee : Nat
  markBps : Nat
  /-- ghost: when the last instruction ran -/
  clock : Int
  /-- ghost: when the latest full pause started -/
  start : Int
  /-- ghost: how many full pauses have started -/
  ep : Nat
  /-- ghost: the end of the last stretch of time a full pause was in force, if any -/
  lastEnd : Option Int

/-- state.rs `pause_now`: a full pause past its `pause_until` reads as a pause of inflows. -/
def Cfg.pauseNow (c : Cfg) (t : Int) : Nat := if c.pause = PAUSE_ALL ∧ c.pauseUntil ≤ t then PAUSE_INFLOWS else c.pause

/-- update_config.rs `check_launch_fee`. -/
def feeOk (rent fee : Nat) : Bool := decide (fee ≤ MAX_LAUNCH_FEE) && (fee == 0 || decide (rent ≤ fee))

/-- initialize_config.rs. -/
def Cfg.init (rent fee : Nat) (now : Int) : Option Cfg :=
  if feeOk rent fee ∧ 0 < now then some ⟨0, 0, fee, 100, now, 0, 0, none⟩ else none

/-- update_config.rs: a `pause_until` further ahead than any full pause could have set counts as none (F-02). -/
def Cfg.untilNow (c : Cfg) (now : Int) : Int := if c.pauseUntil > now + MAX_PAUSE_ALL_SECS then 0 else c.pauseUntil

/-- update_config.rs, the `pause` field. -/
def Cfg.setPause (c : Cfg) (now : Int) (p : Nat) : Option Cfg :=
  if p > PAUSE_ALL then none else
  let pu := c.untilNow now
  let running := c.pause = PAUSE_ALL ∧ pu ≠ 0 ∧ now < pu
  if p = PAUSE_ALL then
    if running then some { c with pause := p }
    else if pu = 0 ∨ pu + PAUSE_EXIT_WINDOW_SECS ≤ now then
      some { c with pause := p, pauseUntil := now + MAX_PAUSE_ALL_SECS, start := now, ep := c.ep + 1 }
    else none
  else if running then some { c with pause := p, pauseUntil := now }
  else if pu ≠ c.pauseUntil then some { c with pause := p, pauseUntil := 0 }
  else some { c with pause := p }

structure Upd where
  fee : Option Nat
  pause : Option Nat
  mark : Option Nat
  other : Bool

/-- The ghosts, before an instruction at `now`: the time since the last one was under `c`, and if a full pause was in
force in it, that stretch ended at `min pauseUntil now`. -/
def Cfg.tick (c : Cfg) (now : Int) : Cfg :=
  { c with clock := now, lastEnd := if c.pause = PAUSE_ALL ∧ c.clock < c.pauseUntil ∧ c.clock < now
                                   then some (min c.pauseUntil now) else c.lastEnd }

/-- `process_update_config` at `now`, all or nothing. First the ghosts (`tick`). -/
def Cfg.update (c : Cfg) (rent : Nat) (now : Int) (u : Upd) : Option Cfg :=
  if now < c.clock then none
  else if u.fee.isNone ∧ u.pause.isNone ∧ u.mark.isNone ∧ u.other = false then none
  else
    let c0 := c.tick now
    let c1 := match u.fee with
      | none => some c0
      | some f => if feeOk rent f then some { c0 with launchFee := f } else none
    let c2 := match c1, u.pause with
      | none, _ => none
      | some c1, none => some c1
      | some c1, some p => c1.setPause now p
    match c2, u.mark with
    | none, _ => none
    | some c2, none => some c2
    | some c2, some m => if m ≤ MAX_MARK_FEE then some { c2 with markBps := m } else none

inductive CReach : Cfg → Prop
  | init {rent fee : Nat} {now : Int} {c : Cfg} : Cfg.init rent fee now = some c → CReach c
  | update {c c' : Cfg} {rent : Nat} {now : Int} {u : Upd} : CReach c → c.update rent now u = some c' → CReach c'

/-! ### What holds in every state -/

structure CInv (c : Cfg) : Prop where
  level : c.pause ≤ PAUSE_ALL
  pos : 0 < c.clock
  all : c.pause = PAUSE_ALL → c.pauseUntil ≠ 0
  window : c.pauseUntil ≠ 0 → c.start ≤ c.clock ∧ c.pauseUntil ≤ c.start + MAX_PAUSE_ALL_SECS
  none_yet : c.pauseUntil = 0 → c.lastEnd = none
  ended : ∀ e, c.lastEnd = some e → e ≤ c.pauseUntil
  past : ∀ e, c.lastEnd = some e → e ≤ c.clock
  fee : c.launchFee ≤ MAX_LAUNCH_FEE
  mark : c.markBps ≤ MAX_MARK_FEE

theorem cinv_init {rent fee : Nat} {now : Int} {c : Cfg} (h : Cfg.init rent fee now = some c) : CInv c := by
  unfold Cfg.init at h
  split at h
  · rename_i hc
    cases h
    simp only [feeOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨(by simp [PAUSE_ALL]), hc.2, (by intro h; cases h), (by intro h; exact absurd rfl h), fun _ => rfl,
      (by intro e h; cases h), (by intro e h; cases h), hc.1.1, by simp [MAX_MARK_FEE]⟩
  · cases h

/-- The sanitising never bites in a reachable state: `pause_until` is never further ahead than a full pause sets it. -/
theorem until_sane {c : Cfg} (i : CInv c) {now : Int} (hn : c.clock ≤ now) :
    ¬ c.pauseUntil > now + MAX_PAUSE_ALL_SECS := by
  intro h
  by_cases h0 : c.pauseUntil = 0
  · rw [h0] at h; simp only [MAX_PAUSE_ALL_SECS] at h; have := i.pos; omega
  · have := i.window h0; omega

/-- The ghost step before the update: still a reachable-looking state. -/
theorem cinv_tick {c : Cfg} (i : CInv c) {now : Int} (hn : c.clock ≤ now) : CInv (c.tick now) := by
  refine ⟨i.level, (by have := i.pos; simp only [Cfg.tick]; omega), i.all, ?_, ?_, ?_, ?_, i.fee, i.mark⟩
  · intro h; have := i.window h; simp only [Cfg.tick] at *; omega
  · intro h
    simp only [Cfg.tick] at *
    split
    · rename_i hc; have := i.all hc.1; contradiction
    · exact i.none_yet h
  · intro e he
    simp only [Cfg.tick] at *
    split at he
    · cases he; omega
    · exact i.ended e he
  · intro e he
    simp only [Cfg.tick] at *
    split at he
    · cases he; omega
    · have := i.past e he; omega

theorem cinv_setPause {c c' : Cfg} {now : Int} {p : Nat} (i : CInv c) (hn : c.clock = now)
    (h : c.setPause now p = some c') : CInv c' := by
  have hs := until_sane i (now := now) (by omega)
  have hs' : c.untilNow now = c.pauseUntil := by simp [Cfg.untilNow, hs]
  unfold Cfg.setPause at h
  rw [hs'] at h
  dsimp only at h
  have hpos := i.pos
  split at h
  · cases h
  rename_i hp
  split at h
  · split at h
    · -- already running: nothing but the level
      rename_i _ hr
      cases h
      exact ⟨(by simp only [PAUSE_ALL] at *; omega), i.pos, fun _ => hr.2.1, i.window, i.none_yet, i.ended, i.past,
        i.fee, i.mark⟩
    · split at h
      · -- a new full pause
        cases h
        refine ⟨(by simp only [PAUSE_ALL] at *; omega), i.pos, ?_, ?_, ?_, ?_, i.past, i.fee, i.mark⟩
        · intro _; simp only [MAX_PAUSE_ALL_SECS]; omega
        · intro _; simp only; omega
        · intro h; simp only [MAX_PAUSE_ALL_SECS] at h; omega
        · intro e he
          have := i.ended e he
          simp only [MAX_PAUSE_ALL_SECS] at *
          omega
      · cases h
  · split at h
    · -- lifted or lowered early
      rename_i hp3 hr
      cases h
      refine ⟨(by dsimp only; simp only [PAUSE_ALL] at *; omega), i.pos, fun h => absurd h hp3, ?_, ?_, ?_, i.past,
        i.fee, i.mark⟩
      · intro _; have := i.window hr.2.1; simp only; omega
      · intro h; simp only at h; omega
      · intro e he; have := i.past e he; simp only; omega
    · split at h
      · rename_i h1; exact absurd rfl h1
      · rename_i hp3 _ _
        cases h
        exact ⟨(by dsimp only; simp only [PAUSE_ALL] at *; omega), i.pos, fun h => absurd h hp3, i.window, i.none_yet,
          i.ended, i.past, i.fee, i.mark⟩

theorem cinv_update {c c' : Cfg} {rent : Nat} {now : Int} {u : Upd} (i : CInv c) (h : c.update rent now u = some c') :
    CInv c' := by
  unfold Cfg.update at h
  split at h
  · cases h
  rename_i hn
  split at h
  · cases h
  have i0 := cinv_tick i (now := now) (by omega)
  dsimp only at h
  have hclock : (c.tick now).clock = now := rfl
  generalize c.tick now = c0 at i0 h hclock
  -- the fee
  have i1 : ∀ c1, (match u.fee with
      | none => some c0
      | some f => if feeOk rent f then some { c0 with launchFee := f } else none) = some c1 →
      CInv c1 ∧ c1.clock = now := by
    intro c1 h1
    cases hf : u.fee with
    | none => rw [hf] at h1; cases h1; exact ⟨i0, hclock⟩
    | some f =>
      rw [hf] at h1
      simp only at h1
      split at h1
      · rename_i hok
        cases h1
        simp only [feeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact ⟨{ i0 with fee := hok.1 }, hclock⟩
      · cases h1
  generalize (match u.fee with
      | none => some c0
      | some f => if feeOk rent f then some { c0 with launchFee := f } else none) = c1 at i1 h
  -- the pause
  have i2 : ∀ c2, (match c1, u.pause with
      | none, _ => none
      | some c1, none => some c1
      | some c1, some p => c1.setPause now p) = some c2 → CInv c2 := by
    intro c2 h2
    cases c1 with
    | none => cases h2
    | some c1 =>
      obtain ⟨j, hj⟩ := i1 c1 rfl
      cases hp : u.pause with
      | none => rw [hp] at h2; cases h2; exact j
      | some p => rw [hp] at h2; exact cinv_setPause j hj h2
  generalize (match c1, u.pause with
      | none, _ => none
      | some c1, none => some c1
      | some c1, some p => c1.setPause now p) = c2 at i2 h
  -- the mark fee
  cases c2 with
  | none => cases h
  | some c2 =>
    have j := i2 c2 rfl
    cases hm : u.mark with
    | none => rw [hm] at h; cases h; exact j
    | some m =>
      rw [hm] at h
      simp only at h
      split at h
      · rename_i hle; cases h; exact { j with mark := hle }
      · cases h

theorem cinv_reach {c : Cfg} (h : CReach c) : CInv c := by
  induction h with
  | init hi => exact cinv_init hi
  | update _ hu ih => exact cinv_update ih hu

/-! ### What that means -/

/-- A full pause is never in force for more than 72 hours: at any time it is, it started at most 72 h before. -/
theorem full_pause_le_72h {c : Cfg} (h : CReach c) {t : Int} (ht : c.clock ≤ t) (hall : c.pauseNow t = PAUSE_ALL) :
    c.start ≤ t ∧ t < c.start + MAX_PAUSE_ALL_SECS := by
  have i := cinv_reach h
  unfold Cfg.pauseNow at hall
  split at hall
  · simp [PAUSE_INFLOWS, PAUSE_ALL] at hall
  · rename_i hn
    have hu := i.all hall
    have hw := i.window hu
    have : ¬ c.pauseUntil ≤ t := fun hc => hn ⟨hall, hc⟩
    omega

/-- `setPause`'s part of the gap: a new full pause starts only 24 h after the last one in force ended. -/
theorem setPause_gap {c1 c2 : Cfg} {now : Int} {p : Nat} (i : CInv c1) (hn : c1.clock = now)
    (h : c1.setPause now p = some c2) (hne : c2.ep ≠ c1.ep) :
    ∀ e, c2.lastEnd = some e → e + PAUSE_EXIT_WINDOW_SECS ≤ c2.start := by
  have hs := until_sane i (now := now) (by omega)
  have hs' : c1.untilNow now = c1.pauseUntil := by simp [Cfg.untilNow, hs]
  unfold Cfg.setPause at h
  rw [hs'] at h
  dsimp only at h
  intro e he
  split at h
  · cases h
  split at h
  · split at h
    · cases h; exact absurd rfl hne
    · split at h
      · rename_i hgap
        cases h
        simp only at he ⊢
        have h1 := i.ended e he
        have h2 : c1.pauseUntil ≠ 0 := fun h0 => by rw [i.none_yet h0] at he; cases he
        simp only [PAUSE_EXIT_WINDOW_SECS] at *
        omega
      · cases h
  · split at h
    · cases h; exact absurd rfl hne
    · split at h <;> (cases h; exact absurd rfl hne)

/-- Every time a new full pause starts, at least 24 hours have passed since the last moment one was in force. -/
theorem full_pause_gap {c c' : Cfg} (h : CReach c) {rent : Nat} {now : Int} {u : Upd}
    (hu : c.update rent now u = some c') (hnew : c'.ep ≠ c.ep) :
    ∀ e, c'.lastEnd = some e → e + PAUSE_EXIT_WINDOW_SECS ≤ c'.start := by
  have i := cinv_reach h
  unfold Cfg.update at hu
  split at hu
  · cases hu
  rename_i hn
  split at hu
  · cases hu
  dsimp only at hu
  have i0 := cinv_tick i (now := now) (by omega)
  have hclock : (c.tick now).clock = now := rfl
  have hep : (c.tick now).ep = c.ep := rfl
  generalize c.tick now = c0 at i0 hu hclock hep
  have i1 : ∀ c1, (match u.fee with
      | none => some c0
      | some f => if feeOk rent f then some { c0 with launchFee := f } else none) = some c1 →
      CInv c1 ∧ c1.clock = now ∧ c1.ep = c.ep := by
    intro c1 h1
    cases hf : u.fee with
    | none => rw [hf] at h1; cases h1; exact ⟨i0, hclock, hep⟩
    | some f =>
      rw [hf] at h1
      simp only at h1
      split at h1
      · rename_i hok
        cases h1
        simp only [feeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact ⟨{ i0 with fee := hok.1 }, hclock, hep⟩
      · cases h1
  generalize (match u.fee with
      | none => some c0
      | some f => if feeOk rent f then some { c0 with launchFee := f } else none) = c1 at i1 hu
  have i2 : ∀ c2, (match c1, u.pause with
      | none, _ => none
      | some c1, none => some c1
      | some c1, some p => c1.setPause now p) = some c2 → c2.ep ≠ c.ep →
      ∀ e, c2.lastEnd = some e → e + PAUSE_EXIT_WINDOW_SECS ≤ c2.start := by
    intro c2 h2 hne
    cases c1 with
    | none => cases h2
    | some c1 =>
      obtain ⟨j, hj, he⟩ := i1 c1 rfl
      cases hp : u.pause with
      | none => rw [hp] at h2; cases h2; exact absurd he hne
      | some p => rw [hp] at h2; exact setPause_gap j hj h2 (by rw [he]; exact hne)
  generalize (match c1, u.pause with
      | none, _ => none
      | some c1, none => some c1
      | some c1, some p => c1.setPause now p) = c2 at i2 hu
  cases c2 with
  | none => cases hu
  | some c2 =>
    cases hm : u.mark with
    | none => rw [hm] at hu; cases hu; exact i2 c' rfl hnew
    | some m =>
      rw [hm] at hu
      simp only at hu
      split at hu
      · cases hu; exact i2 c2 rfl hnew
      · cases hu

theorem setPause_lift (c : Cfg) (now : Int) {p : Nat} (hp : p < PAUSE_ALL) : ∃ c2, c.setPause now p = some c2 := by
  have h1 : ¬ p > PAUSE_ALL := by omega
  have h2 : ¬ p = PAUSE_ALL := by omega
  unfold Cfg.setPause
  simp only [h1, h2, ite_false]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

/-- A pause can always be lifted, or lowered to any level but a full one, by the authority, at any time. -/
theorem pause_can_lift (c : Cfg) {rent : Nat} {now : Int} (hn : c.clock ≤ now) {p : Nat} (hp : p < PAUSE_ALL) :
    ∃ c', c.update rent now ⟨none, some p, none, false⟩ = some c' := by
  obtain ⟨c2, h2⟩ := setPause_lift (c.tick now) now hp
  refine ⟨c2, ?_⟩
  unfold Cfg.update
  simp [show ¬now < c.clock by omega, h2]

/-- The launch fee never passes 0.1 SOL, nor the mark fee 2%. -/
theorem fees_capped {c : Cfg} (h : CReach c) : c.launchFee ≤ MAX_LAUNCH_FEE ∧ c.markBps ≤ MAX_MARK_FEE :=
  have i := cinv_reach h; ⟨i.fee, i.mark⟩

end Lasthand
