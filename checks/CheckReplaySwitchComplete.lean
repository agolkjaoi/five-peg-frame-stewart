import HanoiFreeConclusion

open Hanoi Hanoi.Replay Hanoi.Replay.Switch

#print axioms Landing.wide
#print axioms Located.deadline
#print axioms Payment.next_budget
#print axioms Walk.controlled
#print axioms level_nine_price
#print axioms level_ten_price
#print axioms level_eleven_price
#print axioms level_twelve_price
#print axioms level_thirteen_price
#print axioms level_fourteen_price
#print axioms first_tests
#print axioms middle_control
#print axioms high_control
#print axioms six_residual
#print axioms six_positive_prices
#print axioms FreeSlots.six_from_checked_data
#print axioms FreeSlots.checked_five
#print axioms FreeSlots.six_fs
#print axioms FreeSlots.six_grosu
#print axioms FreeSlots.six_grosu_all

#check six_positive_prices
#check FreeSlots.six_from_checked_data
#check FreeSlots.six_fs
#check FreeSlots.six_grosu_all

example (n : Nat) : Propagation.Plan 3 n (Propagation.distance 3 n) ∧
    (∀ f, Propagation.Plan 3 n f → Propagation.distance 3 n ≤ f) ∧
    TowerLowerBound n 6 (Propagation.distance 3 n) := FreeSlots.six_fs n

example (n : Nat) : ∃ f, (if n < 5 then f=n else 4*f = Propagation.distance 3 n + 11) ∧
    EssentialLowerBound n 6 f ∧ ∃ (c : Board n 6) (xs : List (Move n 6)),
      LegalPath c xs ∧ (∀ i, Essential.Visits xs i) ∧ xs.length = f :=
  FreeSlots.six_grosu_all n

example : EssentialLowerBound 3060 6 4702211 :=
  (FreeSlots.six_fourteenth_cell 680 (by decide)).1
example : Propagation.distance 3 3060 = 18808833 :=
  (FreeSlots.six_fourteenth_cell 680 (by decide)).2.2
example : TowerLowerBound 3060 6 18808833 := by
  have h := (FreeSlots.six_fs 3060).2.2
  rw [(show Propagation.distance 3 3060 = 18808833 from
    (FreeSlots.six_fourteenth_cell 680 (by decide)).2.2)] at h
  exact h
