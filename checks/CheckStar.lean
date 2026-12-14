import HanoiStar

open Hanoi Hanoi.Star Hanoi.Propagation Hanoi.SlotCapacity

#print Chain
#print Feasible
#print BadSix
#check groups_upper
#check upper
#check six_bridge
#check through_65
#check witness
#check conditional_cap
#check single_test
#check tower_from_one_size

#print axioms groups_upper
#print axioms upper
#print axioms six_bridge
#print axioms through_65
#print axioms witness
#print axioms conditional_cap
#print axioms single_test
#print axioms tower_from_one_size

example (cap : FiveCap) {L : Nat} (path : Feasible 6 65 L) : 190 ≤ L := by
  have h := six_bridge path (six_cell cap 35 (by decide)).1
  omega

example (clear : ∀ n ≤ 189125197, ¬ BadSix n) (m : Nat) (small : m ≤ 186229582) :
    Plan 3 m (distance 3 m) := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨n,fit,bad⟩ := conditional_cap small fail
  exact clear n fit bad
