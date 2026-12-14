import HanoiAlternating

open Hanoi Hanoi.Propagation Hanoi.Alternating Hanoi.SlotCapacity

#print Physical
#print Blocks
#print Exact
#check physical_iff
#check half
#check dyadic
#check interpolate
#check upper
#check at_level
#check of_tower_optimality
#check five
#check six
#check six_plus_two

#print axioms physical_iff
#print axioms dyadic
#print axioms interpolate
#print axioms upper
#print axioms of_tower_optimality
#print axioms five
#print axioms six
#print axioms six_plus_two

/-- Explicit names for all three summands in the five-peg theorem. -/
example (n m : Nat) (pos : 0 < m) :
    ∃ a b c, n = a+(b+c) ∧
      (∃ v, Physical 2 n m v (distance 2 a + (distance 1 b + m*distance 0 c))) ∧
      ∀ v L, Physical 2 n m v L → distance 2 a + (distance 1 b + m*distance 0 c) ≤ L := by
  obtain ⟨L,bl,path,low,_⟩ := five n m pos
  cases bl with
  | next a y =>
    cases y with
    | next b z =>
      cases z with
      | last =>
        exact ⟨a,b,_,rfl,physical_iff.mpr path,
          fun v s p => low s (physical_iff.mp ⟨v,p⟩)⟩
