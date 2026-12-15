import HanoiReplayCornerFree

/-! The corrected four-peg inequality for the six-peg application.
Both charges are proved for all slopes and all packet sizes. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual Propagation

theorem high_packet_arm (t : Nat) (line : CorrectedLine t) : HighPacketArm t := by
  intro n z r D S A P Q d F w u a xs ys ls o rev hr cover _ off charge _ large all hit
  obtain ⟨q,lt,cut⟩ := ordered_split o.ranks.order hit
  have on := (o.corridor rev off all hit).2
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  subst z
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rcases charge.above_limit large with ⟨rfl,size⟩|⟨rfl,tw,size⟩
  · exact free_arm o (by omega) cut all rev cover on size
  exact tower_arm line o (by omega) cut all rev cover on tw size

theorem corrected_step (t : Nat) : CornerStep t :=
  step_of_high_packet (high_packet_arm t)

theorem corrected_all (t : Nat) : CorrectedLine t ∧ CorrectedPrice t :=
  corrected_induction (fun j _ => corrected_step j)

theorem reduced_all (t : Nat) : ReducedCases t :=
  reduced_of_corrected (corrected_all t).2

theorem short_all (t : Nat) : ShortStage 0 t :=
  short_of_reduced (reduced_all t)

theorem six_fs_of_schedules (cap : SlotCapacity.FiveCap)
    (schedules : ∀ t, 1 ≤ t → Schedules 0 t) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_fs_of_corner_steps cap corrected_step schedules n

theorem six_essential_of_schedules (cap : SlotCapacity.FiveCap)
    (schedules : ∀ t, 1 ≤ t → Schedules 0 t)
    (t e : Nat) (room : e ≤ width 3 (t+3)) :
    ∃ f, ChangingPath (start 3 (t+3)+e) 6 f ∧
      4*f = cost 3 (t+3) e + 11 ∧
      EssentialLowerBound (start 3 (t+3)+e) 6 f :=
  six_essential_of_corner_steps cap corrected_step schedules t e room

end Hanoi.Replay.Switch
