import HanoiReplaySwitchEight

/-! The row tests and the zero-entry test hold uniformly over all
possible share counts at a fixed weight. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {t g a steps : Nat} {bound : Nat → Nat}

def verifyLevel (t steps : Nat) (bound : Nat → Nat) : Bool :=
  (List.range (2*(t+4))).all fun g =>
    verifyCount t steps bound g && decide (buysAll t g 0 0 0)

theorem Walk.excluded (walk : Walk t g a 0) (room : a ≤ g)
    (cap : g+1 ≤ 2*(t+4)) (test : verifyLevel t steps bound) : False := by
  have h := List.all_eq_true.mp test g (List.mem_range.mpr cap)
  obtain ⟨count,zero⟩ := Bool.and_eq_true_iff.mp h
  have eq := walk.checked room (Nat.zero_le _) count
  subst a
  rw [Walk] at walk
  have fit : buysAll t g 0 0 0 := of_decide_eq_true zero
  exact walk.2 (fit.fits (Nat.le_refl _) (Nat.le_refl _))

theorem schedules_of_no_walk (pos : 1 ≤ t) (size : 2*(t+4) ≤ Propagation.start 2 (t+2))
    (none : ∀ g a, a ≤ g → g+1 ≤ 2*(t+4) → Walk t g a 0 → False) :
    BoundedSchedules t := by
  intro n c left xs P Q f b pre mid post r B u o obs short loc tight tests rg
  apply Classical.byContradiction
  intro fail
  have lower := rg.lower
  have miss := loc.few_after o short pos tight
  obtain ⟨y,z,hor⟩ := horizon miss
  have walk := (hor.landing xs).walk loc o short pos (by omega) miss tight fail
  exact none _ _ (count_subset (fun _ h => h.1)) rg.shares walk

theorem schedules_of_table (pos : 1 ≤ t) (size : 2*(t+4) ≤ Propagation.start 2 (t+2))
    (test : verifyLevel t steps bound) : BoundedSchedules t :=
  schedules_of_no_walk pos size fun _ _ room cap walk => walk.excluded room cap test

theorem price_of_bounded (pos : 1 ≤ t) (proof : BoundedSchedules t) : Price 3 t :=
  six_price (short_all t) (schedules_of_remaining pos (remaining_of_bounded pos proof))

def limitsNine : Nat → Nat
  | 1 => 20
  | 2 => 17
  | 3 => 8
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem nine_table : verifyLevel 5 32 limitsNine := by decide +kernel

theorem level_nine_schedules : BoundedSchedules 5 :=
  schedules_of_table (by decide) (by simp [Propagation.start]) nine_table

theorem level_nine_price : Price 3 5 :=
  price_of_bounded (by decide) level_nine_schedules

def limitsTen : Nat → Nat
  | 1 => 37
  | 2 => 30
  | 3 => 19
  | 4 => 4
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_table : verifyLevel 6 66 limitsTen := by decide +kernel

theorem level_ten_schedules : BoundedSchedules 6 :=
  schedules_of_table (by decide) (by simp [Propagation.start]) ten_table

theorem level_ten_price : Price 3 6 :=
  price_of_bounded (by decide) level_ten_schedules

end Hanoi.Replay.Switch
