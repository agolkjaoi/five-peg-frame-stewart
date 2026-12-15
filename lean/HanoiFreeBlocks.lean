import HanoiFreeSmall

/-! A dynamic program for partitioning the ordered slots. Each block
is relaxed to the union of its masks. The proof counts the active disks
in the two sides independently, allowing an overlap at every cut. -/
namespace Hanoi.FreeSlots
open Replay

variable {a b l m n : Nat} {A B : Slots} {d : List Nat}

theorem merge (a b : Nat) (A : Slots) : Subsumed (a::b::A) ((a ||| b)::A) := by
  have first : subset a (a ||| b) = true := by
    unfold subset
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_and,Nat.testBit_or]; exact Or.inl
  have last : subset b (a ||| b) = true := by
    unfold subset
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_and,Nat.testBit_or]; exact Or.inr
  exact (nested first last).append (.refl A)

/-- No upper bound is asserted for an entry at least 32. -/
def Entry (A : Slots) (m : Nat) := m < 32 → Bound A m

inductive Table : Slots → List Nat → Prop
  | nil : Table [] [0]
  | next {a A m d} (b : Entry (a::A) m) (tail : Table A d) :
      Table (a::A) (m::d)

theorem Table.head (h : Table A (m::d)) : Entry A m := by
  cases h with
  | nil => exact fun _ => bound_empty
  | next b _ => exact b

/-- Try all allowed lengths of the first block. Prices of proper
suffixes are read in order from the precomputed table. -/
def block (l : Nat) : Nat → Slots → List Nat → Nat
  | a, A, m::d =>
    if a < 31 && cost a ≤ l then
      match A with
      | [] => cost a + m
      | b::B => min (cost a+m) (block l (a ||| b) B d)
    else 32
  | _, _, [] => 32

def tableFor (l : Nat) : Slots → List Nat
  | [] => [0]
  | a::A =>
    let d := tableFor l A
    block l a A d :: d

def blocks (l : Nat) (A : Slots) : Nat := (tableFor l A).headD 32


theorem block_bound (prices : Prices l) (h : Table A d) (a : Nat) :
    Entry (a::A) (block l a A d) := by
  induction h generalizing a with
  | nil =>
    rw [block]
    split
    · rename_i yes
      simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
      intro _ n live
      exact prices _ yes.1 yes.2 live
    · intro bad; omega
  | @next b B m d paid tail ih =>
    rw [block]
    split
    · rename_i yes
      simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
      change Entry _ (min (cost a+m) (block l (a ||| b) B d))
      by_cases lt : cost a + m ≤ block l (a ||| b) B d
      · rw [Nat.min_eq_left lt]
        intro fit n live
        exact Bound.add (A := [a]) (B := b::B) (prices a yes.1 yes.2)
          (paid (by omega)) live
      · rw [Nat.min_eq_right (by omega)]
        intro fit n live
        exact ih _ fit ((merge a b B).feasible live)
    · intro bad; omega

theorem table_sound (prices : Prices l) (A : Slots) : Table A (tableFor l A) := by
  induction A with
  | nil => exact .nil
  | cons a A ih => exact .next (block_bound prices ih a) ih

theorem blocks_sound (prices : Prices l) (A : Slots) : Entry A (blocks l A) := by
  cases A with
  | nil => exact fun _ => bound_empty
  | cons a A => exact block_bound prices (table_sound prices A) a


theorem block_safe (prices : Prices l) (small : n < 32) :
    Safe (fun A => decide (blocks l A ≤ n)) n := by
  intro A pass j live
  have fit := of_decide_eq_true pass
  exact Nat.le_trans (blocks_sound prices A (by omega) live) fit

/-- Propose a partition at each node before exposing another disk. -/
def exhaust (l : Nat) : Nat → Test
  | 0, A => decide (blocks l A = 0)
  | n+1, A =>
    decide (blocks l A ≤ n+1) || children (exhaust l n) A

theorem exhaust_safe (prices : Prices l) (small : n < 32) : Safe (exhaust l n) n := by
  induction n with
  | zero =>
    intro A pass j live
    rw [exhaust,decide_eq_true_eq] at pass
    have bound := blocks_sound prices A (by omega) live
    omega
  | succ n ih =>
    intro A pass j live
    rw [exhaust,Bool.or_eq_true] at pass
    rcases pass with yes | yes
    · exact block_safe prices small A yes live
    · exact children_bound (ih (by omega)) yes live

end Hanoi.FreeSlots
