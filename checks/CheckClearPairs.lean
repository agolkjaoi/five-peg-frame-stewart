import HanoiClearPairs

open Hanoi Hanoi.ClearPairs Hanoi.Propagation

#print FiveTest
#print Clears
#print Cross
#check local_five
#check seven_nonowners
#check seven_line
#check seven_cell
#check seven_through_126
#print axioms local_five
#print axioms seven_line
#print axioms seven_cell
#print axioms seven_through_126

example (test : FiveTest) :
    EssentialLowerBound 126 7 371 ∧ ChangingPath 126 7 371 ∧ distance 4 126 = 1471 :=
  seven_cell test 70 (by decide)
