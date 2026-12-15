import HanoiFreeConclusion

open Hanoi Hanoi.FreeSlots

#print axioms thread_high
#print axioms excluded_of_no_pack
#print axioms Pack.split
#print axioms Feasible.child
#print axioms push_sound
#print axioms embeds_sound
#print axioms children_bound
#print axioms small_prices
#print axioms blocks_sound
#print axioms verify_sound
#print axioms check_bound
#print axioms four
#print axioms five_of_certificate
#print axioms checked_five
#print axioms five
#print axioms six_cell
#print axioms six_through_70
#print axioms six_eight
#print axioms six_fifth_cell
#print axioms six_through_126
#print axioms six_sixteen
#print axioms six_sixth_cell
#print axioms six_through_210
#print axioms six_thirty_two
#print axioms six_seventh_cell
#print axioms six_through_330
#print axioms six_exact_cell
#print axioms six_sixty_four
#print axioms six_eighth_cell
#print axioms six_through_495
#print axioms six_fs
#print axioms six_essential

#check five
#check six_through_70
#check six_eight
#check six_fifth_cell
#check six_through_126
#check six_sixteen
#check six_sixth_cell
#check six_through_210
#check six_thirty_two
#check six_seventh_cell
#check six_through_330
#check six_exact_cell
#check six_sixty_four
#check six_eighth_cell
#check six_through_495
#check six_fs
#check six_essential

/-- Neither an absent root nor an unchecked child is accepted. -/
example : check 10 20 [31] [] = false := by decide +kernel
example : check 4 10 [15] [[([15],[])]] = false := by decide +kernel

/-- An invalid permutation contributes no usable slots. -/
example : clone #[[31]] 0 = [] := by decide +kernel

example : EssentialLowerBound 70 6 195 := (six_cell 35 (by decide)).1
example : Propagation.distance 3 70 = 769 := (six_cell 35 (by decide)).2.2
example : EssentialLowerBound 126 6 643 := (six_fifth_cell 56 (by decide)).1
example : ChangingPath 126 6 643 := (six_fifth_cell 56 (by decide)).2.1
example : Propagation.distance 3 126 = 2561 := (six_fifth_cell 56 (by decide)).2.2
example : TowerLowerBound 126 6 2561 := by
  have h := (six_through_126 126 (by decide)).2.2
  rw [show Propagation.distance 3 126 = 2561 from (six_fifth_cell 56 (by decide)).2.2] at h
  exact h

example : EssentialLowerBound 210 6 1987 := (six_sixth_cell 84 (by decide)).1
example : ChangingPath 210 6 1987 := (six_sixth_cell 84 (by decide)).2.1
example : Propagation.distance 3 210 = 7937 := (six_sixth_cell 84 (by decide)).2.2
example : TowerLowerBound 210 6 7937 := by
  have h := (six_through_210 210 (by decide)).2.2
  rw [show Propagation.distance 3 210 = 7937 from (six_sixth_cell 84 (by decide)).2.2] at h
  exact h

example : EssentialLowerBound 330 6 5827 := (six_seventh_cell 120 (by decide)).1
example : ChangingPath 330 6 5827 := (six_seventh_cell 120 (by decide)).2.1
example : Propagation.distance 3 330 = 23297 := (six_seventh_cell 120 (by decide)).2.2
example : TowerLowerBound 330 6 23297 := by
  have h := (six_through_330 330 (by decide)).2.2
  rw [show Propagation.distance 3 330 = 23297 from (six_seventh_cell 120 (by decide)).2.2] at h
  exact h

example : EssentialLowerBound 495 6 16387 := (six_eighth_cell 165 (by decide)).1
example : ChangingPath 495 6 16387 := (six_eighth_cell 165 (by decide)).2.1
example : Propagation.distance 3 495 = 65537 := (six_eighth_cell 165 (by decide)).2.2
example : TowerLowerBound 495 6 65537 := by
  have h := (six_through_495 495 (by decide)).2.2
  rw [show Propagation.distance 3 495 = 65537 from (six_eighth_cell 165 (by decide)).2.2] at h
  exact h

/-- The purely logical consequence, separated from the trust placed in
the native evaluation of the five-peg certificate. -/
theorem from_checked_data (data : String) (ok : validFive data = true) :
    SlotCapacity.FiveCap :=
  five_of_certificate four data ok

#print axioms from_checked_data
