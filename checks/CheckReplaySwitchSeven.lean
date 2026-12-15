import HanoiReplaySwitchResidual

open Hanoi Hanoi.Replay Hanoi.Replay.Switch

#print axioms Packets.gather_clear
#print axioms Located.standing_line
#print axioms Located.standing_cost
#print axioms Located.rise_bound
#print axioms Landing.walk
#print axioms Payment.seven
#print axioms no_walk_seven
#print axioms Located.seven_small
#print axioms Service.one_pass
#print axioms split_subset
#print axioms Horizon.split_clear
#print axioms Walk.many_free
#print axioms level_seven_schedules
#print axioms level_seven_price
#print axioms remaining_of_residual

#check level_seven_price
#check remaining_of_residual

example : General.Price 3 3 := level_seven_price
example : PairPrice 6 16 1986 := by
  have h : General.Price 3 3 := level_seven_price
  have eq : General.charge 3 3 = 1986 := by
    simp [General.charge,General.K,threeDeficit,IntervalBound.tri]
  rw [General.Price,eq] at h
  exact @h
