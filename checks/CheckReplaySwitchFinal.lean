import HanoiReplaySwitchResidual

open Hanoi Hanoi.Replay Hanoi.Replay.Switch

#print axioms GatherBook.tests
#print axioms GatherBook.eight
#print axioms GatherBook.nine
#print axioms GatherBook.small_gather
#print axioms GatherBook.six_from_eight
#print axioms GatherBook.six_from_nine
#print axioms GatherBook.row_cap
#print axioms select_nine
#print axioms Located.final_fits
#print axioms Located.nine_clear
#print axioms Located.eight_clear
#print axioms Packets.park_pair
#print axioms Located.one_park_cost
#print axioms Located.pair_fits
#print axioms Located.seven_clear
#print axioms Located.launch_fits
#print axioms Located.six_parks
#print axioms Located.hard_five
#print axioms bounded_of_residual

#check Located.final_gather
#check Located.final_fits
#check Located.hard_five
#check bounded_of_residual

example (c : Board 6 4) (a : Fin 4) : Reach c (fun _ => a) 17 :=
  GatherBook.small_gather c a (Nat.le_refl _)
