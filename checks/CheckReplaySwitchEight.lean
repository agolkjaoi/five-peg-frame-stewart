import HanoiReplaySwitchResidual

open Hanoi Hanoi.Replay Hanoi.Replay.Switch

#print axioms jump_eq
#print axioms prefix_update
#print axioms Lines.advance
#print axioms Located.lines_bound
#print axioms Located.loan_bound
#print axioms Payment.row
#print axioms eight_table
#print axioms Walk.checked
#print axioms no_walk_eight
#print axioms Walk.eight_large
#print axioms level_eight_schedules
#print axioms level_eight_price
#print axioms remaining_of_residual

#check level_eight_price
#check remaining_of_residual

example : General.Price 3 4 := level_eight_price
example : PairPrice 6 32 5826 := by
  have h : General.Price 3 4 := level_eight_price
  have eq : General.charge 3 4 = 5826 := by
    simp [General.charge,General.K,threeDeficit,IntervalBound.tri]
  rw [General.Price,eq] at h
  exact @h
