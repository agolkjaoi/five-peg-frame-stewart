import HanoiFreeConclusion
import HanoiReplayFiveExact

/-! Six-peg distances stated using only the puzzle rules and the
Frame–Stewart recurrence. Disk numbers increase with size. -/
namespace Hanoi
open Propagation

private theorem plan_four_of_split {n f : Nat} (p : FourSplitPlan n f) : Plan 1 n f := by
  induction p with
  | empty => exact .empty 0
  | split v _ ih => exact .split (Nat.succ_pos v) ih (.three (v+1))

private theorem plan_five_of_split {n f : Nat} (p : FiveSplitPlan n f) : Plan 2 n f := by
  induction p with
  | empty => exact .empty 1
  | split v _ ih =>
    exact .split (Nat.succ_pos v) ih (plan_four_of_split (frameFour_spec _).1)

private theorem has_six_plan (n : Nat) : ∃ f, Plan 3 n f := by
  cases n with
  | zero => exact ⟨0,.empty 2⟩
  | succ v =>
    refine ⟨frameFive (v+1),?_⟩
    simpa using Plan.split (Nat.succ_pos v) (.empty 2)
      (plan_five_of_split (frameFive_spec (v+1)).1)

/-- The minimum over split plans alone. -/
noncomputable def frameSix (n : Nat) := (least_witness (has_six_plan n)).choose

theorem frameSix_spec (n : Nat) :
    Plan 3 n (frameSix n) ∧ ∀ f, Plan 3 n f → frameSix n ≤ f :=
  (least_witness (has_six_plan n)).choose_spec

/-- The usual recurrence with an attained minimum over all splits with
a nonempty larger group. -/
def SixRecurrence (F : Nat → Nat) : Prop :=
  F 0 = 0 ∧
  (∀ u k, 0 < k → F (u+k) ≤ 2*F u + frameFive k) ∧
  (∀ n, 0 < n → ∃ u k, 0 < k ∧ n = u+k ∧ F n = 2*F u + frameFive k)

theorem frameSix_recurrence : SixRecurrence frameSix := by
  have split (u k : Nat) (hk : 0 < k) :
      frameSix (u+k) ≤ 2*frameSix u + frameFive k :=
    (frameSix_spec _).2 _ (.split hk (frameSix_spec u).1
      (plan_five_of_split (frameFive_spec k).1))
  refine ⟨Nat.eq_zero_of_le_zero ((frameSix_spec 0).2 0 (.empty 2)),split,?_⟩
  suffices step : ∀ n f, Plan 3 n f → 0 < n → f = frameSix n →
      ∃ u k, 0 < k ∧ n = u+k ∧ frameSix n = 2*frameSix u + frameFive k from
    fun n hn => step n _ (frameSix_spec n).1 hn rfl
  intro n f plan hn eq
  cases plan with
  | empty => omega
  | @split _ u k a b hk small large =>
    have first := (frameSix_spec u).2 _ small
    have second := (distance_spec 2 k).2 b large.transfer
    rw [Replay.five_distance] at second
    exact ⟨u,k,hk,rfl,Nat.le_antisymm (split u k hk) (by omega)⟩

theorem SixRecurrence.unique {F G : Nat → Nat} (f : SixRecurrence F)
    (g : SixRecurrence G) (n : Nat) : F n = G n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases zero : n = 0
    · rw [zero,f.1,g.1]
    obtain ⟨u,k,hk,ek,ef⟩ := f.2.2 n (by omega)
    obtain ⟨v,j,hj,ej,eg⟩ := g.2.2 n (by omega)
    have hf := f.2.1 v j hj
    have hg := g.2.1 u k hk
    rw [← ej,ih v (by omega)] at hf
    rw [← ek,← ih u (by omega)] at hg
    omega

namespace Replay

theorem six_distance (n : Nat) : distance 3 n = frameSix n :=
  Nat.le_antisymm ((distance_spec 3 n).2 _ (frameSix_spec n).1.transfer)
    ((frameSix_spec n).2 _ (FreeSlots.six_fs n).1)

/-- For any distinct source and target, a path attains the recurrence
and every legal path with those endpoints costs at least that much. -/
theorem six_exact (n : Nat) (a b : Fin 6) (ab : a ≠ b) :
    (∃ ms : List (Move n 6), LegalPath (fun _ => a) ms ∧
      run (fun _ => a) ms = (fun _ => b) ∧ ms.length = frameSix n) ∧
    (∀ ms : List (Move n 6), LegalPath (fun _ => a) ms →
      run (fun _ => a) ms = (fun _ => b) → frameSix n ≤ ms.length) := by
  have lower := tower_lower 3 n a b ab
  rw [six_distance] at lower
  obtain ⟨ms,leg,last,len⟩ := (frameSix_spec n).1.transfer a b
  exact ⟨⟨ms,leg,last,Nat.le_antisymm len (lower ms leg last)⟩,lower⟩

/-- Free endpoints. Every disk must occur in the move list. -/
theorem six_essential_exact (n : Nat) :
    ∃ f, (if n < 5 then f = n else 4*f = frameSix n + 11) ∧
      (∃ (c : Board n 6) (ms : List (Move n 6)), LegalPath c ms ∧
        (∀ i, Essential.Visits ms i) ∧ ms.length = f) ∧
      (∀ (c : Board n 6) (ms : List (Move n 6)), LegalPath c ms →
        (∀ i, Essential.Visits ms i) → f ≤ ms.length) := by
  obtain ⟨f,price,lower,upper⟩ := FreeSlots.six_grosu_all n
  rw [six_distance] at price
  exact ⟨f,price,upper,lower⟩

end Replay
end Hanoi
