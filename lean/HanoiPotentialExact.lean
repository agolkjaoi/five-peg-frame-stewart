import HanoiPotential
import HanoiAllExact

/-! Use the existing definition of frameStewart and its specification
as the minimum over recursive plans. The supporting lines below come
from Potential.upgrade. checks/ReplayPotentialKernel.lean independently
checks that neither of the old exactness proofs nor the old doubling
step is in the transitive proof dependencies. -/
namespace Hanoi.Replay.AllPegWitness.Potential
open Propagation

theorem frameStewart_distance (i n : Nat) : distance i n = frameStewart (i+3) n :=
  Nat.le_antisymm ((tower Potential.upgrade i n).2.1 _ (frameStewart_spec i n).1)
    ((frameStewart_spec i n).2 _ (tower Potential.upgrade i n).1)

/-- Tower transfers between arbitrary distinct pegs. -/
theorem frame_stewart_exact (p n : Nat) (hp : 3 ≤ p) (a b : Fin p) (ab : a ≠ b) :
    (∃ ms : List (Move n p), LegalPath (fun _ => a) ms ∧
      run (fun _ => a) ms = (fun _ => b) ∧ ms.length = frameStewart p n) ∧
    (∀ ms : List (Move n p), LegalPath (fun _ => a) ms →
      run (fun _ => a) ms = (fun _ => b) → frameStewart p n ≤ ms.length) := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  have lower := tower_lower i n a b ab
  rw [Potential.frameStewart_distance] at lower
  obtain ⟨ms,leg,last,len⟩ := (frameStewart_spec i n).1.transfer a b
  exact ⟨⟨ms,leg,last,Nat.le_antisymm len (lower ms leg last)⟩,lower⟩

/-- Free initial and final configurations. Every disk must move at least once. -/
theorem grosu_exact (p n : Nat) (hp : 3 ≤ p) :
    ∃ f, (if n < p-1 then f = n else 4*f = frameStewart p n + 2*p-1) ∧
      (∃ (c : Board n p) (ms : List (Move n p)), LegalPath c ms ∧
        (∀ j, Essential.Visits ms j) ∧ ms.length = f) ∧
      (∀ (c : Board n p) (ms : List (Move n p)), LegalPath c ms →
        (∀ j, Essential.Visits ms j) → f ≤ ms.length) := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  obtain ⟨f,price,path,lower⟩ := gamma Potential.upgrade i n
  rw [Potential.frameStewart_distance] at price
  exact ⟨f,by split at price <;> split <;> omega,path,lower⟩

end Hanoi.Replay.AllPegWitness.Potential
