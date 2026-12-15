import HanoiReplayCornerComplete

open Hanoi Hanoi.Essential Hanoi.Replay Hanoi.Replay.Switch Hanoi.Replay.General
  Hanoi.Replay.General.Virtual

#print axioms Layout.replace
#print axioms rebuild_arm
#print axioms Triangle.end_pair
#print axioms Rebuild.edge
#print axioms TowerEnd.after_hit
#print axioms tower_fresh
#print axioms tower_packet
#print axioms tower_arm
#print axioms Leaders.two_moves
#print axioms Opening.depart_cost
#print axioms Leaders.early
#print axioms Leaders.late
#print axioms free_arm
#print axioms high_packet_arm
#print axioms corrected_all
#print axioms short_all
#print axioms six_fs_of_schedules
#print axioms six_essential_of_schedules
#print Opening
#print CorrectedLine
#print CorrectedPrice
#print ShortStage
#print Schedules
#print SlotCapacity.FiveCap
#check corrected_all
#check short_all
#check six_fs_of_schedules
#check six_essential_of_schedules

namespace TestedCorner

/-- At equality the replacement may use the sole suffix letter.
The first two edges already use all three pegs. -/
theorem tight : Rebuild ([0,1,2] : List (Fin 4)) 2 [edge 1 0] 2 6 3 := by
  have tri : Triangle ([0,1,2] : List (Fin 4)) := ⟨by decide,rfl⟩
  exact Rebuild.synth (n := 1) (A := 1) (C := 0) tri (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ => .refl _) (by decide)

/-- A noncyclic sequence, with a repeated first edge, also qualifies. -/
theorem repeats : Fits ([0,1,2] : List (Fin 4)) 3 [edge 1 0, edge 1 0, edge 2 0] := by
  refine .inr ⟨by decide,?_⟩
  intro A mem off
  have a := off.step.1
  have b := off.step.2.step.2.step.1
  simp at mem
  omega

theorem price_from_schedules (t : Nat) (h : Schedules 0 t) : Price 3 t :=
  six_price (short_all t) h

#print axioms tight
#print axioms repeats
#print axioms price_from_schedules
end TestedCorner
