import HanoiParkingExtension

open Hanoi Hanoi.ParkingExtension

#check below
#check extend
#check support
#check aligned
#check five_two
#check five_parking_exact
#check six_line
#check six_two
#print axioms aligned
#print axioms five_two
#print axioms five_parking_exact
#print axioms six_two

example {m L : Nat} (f : Fin 3 → Fin 5) (inj : ∀ a b, f a = f b → a = b)
    {a : Fin 3} {c : Board m 5}
    (prep : Reach (fun _ => f a) c L) (free : ∀ t b, c t ≠ f b) :
    8*m ≤ L+80 := by
  have h := five_two 3 f inj prep free
  simp [Propagation.start,Propagation.base] at h
  omega

open Hanoi.Propagation

/-- Worked example from the Japanese guide, pages 25 and 26. -/
theorem park_23 : Park 23 0 3 4 104 ∧ ∀ L, Park 23 0 3 4 L → 104 ≤ L := by
  let f : Fin 3 → Fin 5 := fun i => ⟨i.val,by omega⟩
  have inj : ∀ a b, f a = f b → a = b := fun a b e => Fin.ext (congrArg (@Fin.val 5) e)
  have off : ∀ i, (3 : Fin 5) ≠ f i ∧ (4 : Fin 5) ≠ f i := by
    intro i
    simp [f,Fin.ext_iff]
    omega
  constructor
  · have small : Plan 2 17 87 := by
      simpa [start,base,cost] using cell_plan 2 3 7 (by simp [width])
    have rest : Plan 1 6 17 := by
      simpa [start,base,cost] using cell_plan 1 3 0 (Nat.zero_le _)
    exact two_plan f inj 0 3 4 (by decide) off small rest
  · rintro L ⟨v,h,z⟩
    have lower := five_two 3 f inj (a := 0) h (by
      intro i j
      rcases z i with e | e
      · rw [e]; exact (off j).1
      · rw [e]; exact (off j).2)
    simp [start,base] at lower
    omega

#print axioms park_23
