import HanoiSixExact

/-! Audit the move rules, the attained minimum recurrence and the
two six-peg statements, including the exact legal path witnesses. -/
open Hanoi Hanoi.Replay

#print Hanoi.Legal
#print Hanoi.LegalPath
#print Hanoi.place
#print Hanoi.run
#print Hanoi.Essential.Visits
#print Hanoi.SixRecurrence
#check frameSix_recurrence
#check SixRecurrence.unique
#check six_exact
#check six_essential_exact
#print axioms frameSix_recurrence
#print axioms SixRecurrence.unique
#print axioms six_distance
#print axioms six_exact
#print axioms six_essential_exact

/-- Replace the split-plan definition by any function satisfying the recurrence. -/
example (F : Nat → Nat) (recurrence : SixRecurrence F)
    (n : Nat) (a b : Fin 6) (ab : a ≠ b) :
    (∃ ms : List (Move n 6), LegalPath (fun _ => a) ms ∧
      run (fun _ => a) ms = (fun _ => b) ∧ ms.length = F n) ∧
    (∀ ms : List (Move n 6), LegalPath (fun _ => a) ms →
      run (fun _ => a) ms = (fun _ => b) → F n ≤ ms.length) := by
  rw [recurrence.unique frameSix_recurrence n]
  exact six_exact n a b ab

example : frameSix 0 = 0 := frameSix_recurrence.1
example : frameSix 71 = 801 := by
  rw [← six_distance]
  exact (FreeSlots.six_fifth_cell 1 (by decide)).2.2

example : frameSix 495 = 65537 := by
  rw [← six_distance]
  exact (FreeSlots.six_eighth_cell 165 (by decide)).2.2

example : frameSix 3060 = 18808833 := by
  rw [← six_distance]
  exact (FreeSlots.six_fourteenth_cell 680 (by decide)).2.2

example : ∃ (c : Board 71 6) (xs : List (Move 71 6)),
    LegalPath c xs ∧ (∀ i, Essential.Visits xs i) ∧ xs.length = 203 := by
  obtain ⟨f,price,⟨c,xs,leg,live,len⟩,_⟩ := six_essential_exact 71
  have val : frameSix 71 = 801 := by
    rw [← six_distance]
    exact (FreeSlots.six_fifth_cell 1 (by decide)).2.2
  rw [if_neg (by decide),val] at price
  exact ⟨c,xs,leg,live,by omega⟩
