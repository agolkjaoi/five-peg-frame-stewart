import HanoiReplaySwitchResidual

open Hanoi Hanoi.Replay Hanoi.Replay.Switch

#print axioms Quote.rank
#print axioms Quote.advance
#print axioms Reserve.advance
#print axioms Reserve.finish
#print axioms reserve_start
#print axioms Located.iterate
#print axioms Located.chain_cost
#print axioms Horizon.entry
#print axioms Horizon.untouched_rate
#print axioms Located.projected_rate
#print axioms Horizon.failure
#print axioms TwinCase.six
#print axioms Located.six_small
#print axioms GatherBook.six_from_ten
#print axioms Located.eleven_clear
#print axioms Located.ten_clear
#print axioms level_six_schedules
#print axioms level_six_price
#print axioms remaining_of_residual

#check level_six_price
#check remaining_of_residual

example : General.Price 3 2 := level_six_price
example : PairPrice 6 8 642 := by
  have h : General.Price 3 2 := level_six_price
  have eq : General.charge 3 2 = 642 := by
    simp [General.charge,General.K,threeDeficit,IntervalBound.tri]
  rw [General.Price,eq] at h
  exact @h
