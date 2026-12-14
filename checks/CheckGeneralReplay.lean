import HanoiReplayResidue

open Hanoi Hanoi.Replay Hanoi.Replay.General

-- The bounded tests are hypotheses. Print their exact definitions.
#print General.Cases
#print SixCore
#print SixSecond
#check exact_of_cases
#check six_obstruction
#check six_through_seventy
#print axioms fork_after
#print axioms Support.suffix
#print axioms General.five
#print axioms prepared_pair
#print axioms price_of_light
#print axioms price_of_cases
#print axioms Window.bounds
#print axioms Window.shared
#print axioms cap_arm
#print axioms cap_total
#print axioms first_six_sizes
#print axioms first_price
#print axioms second_price
#print axioms six_through_seventy
#print axioms six_essential
#print axioms six_obstruction
#print axioms exact_of_cases
#print Tests
#check finite_obstruction
#print axioms finite_tower
#print axioms finite_essential
#print axioms finite_obstruction

#print General.Remaining
#print General.Obstructed
#check General.at_most_one
#check General.local_failure
#check General.exact_of_remaining
#print axioms General.Virtual.plant
#print axioms General.Virtual.Ready.fund
#print axioms General.Virtual.disjoint
#print axioms General.Virtual.one_shared
#print axioms General.at_most_one
#print axioms General.obstructed
#print axioms General.six_residue
#print axioms General.erased_guard
#print axioms General.packet_bound
#print axioms General.first_six_packet
#print axioms General.exclusive_peg
#print axioms General.two_guards
#print axioms General.Obstructed.swap
#print axioms General.six_remaining
#print axioms General.single_survivor
#print axioms General.second_threshold
#print axioms General.exact_of_remaining
#print axioms General.local_failure

-- No lower-peg hypothesis remains for six pegs.
example {m t : Nat} {c : Board m 6} {xs ys : List (Move m 6)} {P Q : Fin 6}
    (ne : P ≠ Q) (lx : LegalPath c xs) (ly : LegalPath c ys)
    (ox : Avoids P (word c xs)) (oy : Avoids Q (word c ys))
    (cover : ∀ j, Essential.Visits xs j ∨ Essential.Visits ys j)
    (few : count (fun j => Essential.Visits xs j ∧ Essential.Visits ys j) ≤ 1) :
    General.Paid (2^(t+1)) (General.charge 3 t) m (word c xs) (word c ys) :=
  General.at_most_one (i := 1) (fun j _ => General.five j) ne lx ly ox oy cover few

example (h : ∀ j, j < 2 → Remaining 0 j) (e : Nat) (room : e ≤ 35) :
    Propagation.distance 3 (35+e) = 209+16*e := by
  have prices := local_prices 1 2 (fun i j hi hj => by
    rw [show i=0 by omega]
    exact h j (by omega))
  have eq := tower_cell 3 2 e (by simpa [Propagation.width] using room) prices
  simpa [Propagation.start,Propagation.cost,Propagation.base] using eq

-- Detect a shift by one peg or one level in the arithmetic.
example : General.charge 3 0 = 54 ∧ General.charge 3 1 = 194 ∧
    A 2 0 = 40 ∧ A 2 1 = 140 ∧ K 2 2 = 190 ∧ K 2 3 = 638 := by
  simp [General.charge,A,K,threeDeficit,IntervalBound.tri]

example (h : SixCore) (k : SixSecond) : Propagation.distance 3 41 = 305 :=
  six_through_seventy h k 6 (by decide)
