import HanoiReplaySwitchResidual

open Hanoi Hanoi.Replay Hanoi.Replay.Switch

#print axioms Trace.departure
#print axioms trace_projection
#print axioms gate_first
#print axioms traced_gate
#print axioms observation_gate
#print axioms charged_observation
#print axioms Located.gate_cost
#print axioms Located.copies_before
#print axioms Located.before_fits
#print axioms Located.six_clear
#print axioms Located.five_clear
#print axioms gate_four
#print axioms Located.long_impossible
#print axioms Located.last_clear
#print axioms level_five_schedules
#print axioms level_five_price
#print axioms remaining_of_residual

#check level_five_price
#check remaining_of_residual

example : General.Price 3 1 := level_five_price
example : PairPrice 6 4 194 := by
  have h : General.Price 3 1 := level_five_price
  rw [General.Price,level_five_constants.1] at h
  exact @h
