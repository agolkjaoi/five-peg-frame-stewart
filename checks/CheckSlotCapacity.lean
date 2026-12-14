import HanoiSlotCapacity

open Hanoi Hanoi.Replay Hanoi.SlotCapacity

#print EssentialShadows.Excluded
#print FiveCap
#print Budget
#print Test
#check tower_clip
#check same_size
#check fourth_cell
#check six_cell
#check six_through_70
#check six_next
#check six_slack
#check profile_count
#check step_at_length
#check tight_count
#check six_profiles
#check six_first
#check tests_of_prices
#check optimal_of_tests
#print axioms tower_clip
#print axioms same_size
#print axioms EssentialShadows.Excluded.bound
#print axioms EssentialShadows.fourth_weight_of_cap
#print axioms fourth_cell
#print axioms six_cell
#print axioms six_through_70
#print axioms six_next
#print axioms six_slack
#print axioms profile_count
#print axioms step_at_length
#print axioms tight_count
#print axioms six_profiles
#print axioms six_first
#print axioms tests_of_prices
#print axioms optimal_of_tests

example (cap : FiveCap) : Propagation.distance 3 70 = 769 :=
  (six_cell cap 35 (by decide)).2.2

example (cap : FiveCap) : EssentialLowerBound 70 6 195 :=
  (six_cell cap 35 (by decide)).1
