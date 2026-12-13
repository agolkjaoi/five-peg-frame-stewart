import HanoiLargeLevel
import HanoiReplayFourExact

/-! Discharge the four-peg hypotheses in the original cutoff theorem.
This reduction is independent of the outstanding five-peg replay price. -/
namespace Hanoi.Replay
open MarkProblem Propagation

theorem least_failure_le_cutoff {n : Nat}
    (failure : ¬ TowerLowerBound (n+1) 5 (frameFive (n+1)))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k)) :
    n+1 ≤ 11478429700 :=
  least_failure_le_cutoff_from_four_pegs failure smaller four_tower
    (fun k hk => (four_grosu k hk).1)

theorem all_sizes_of_check
    (checked : ∀ k, k ≤ 11478429700 → TowerLowerBound k 5 (frameFive k)) :
    ∀ k, TowerLowerBound k 5 (frameFive k) :=
  all_sizes_of_finite_check_from_four_pegs four_tower (fun k hk => (four_grosu k hk).1) checked

/-- The distance formulation includes the constructive upper bound. -/
theorem finite_reduction :
    (∀ n, distance 2 n = frameFive n) ↔
    ∀ n, n ≤ 11478429700 → distance 2 n = frameFive n := by
  refine ⟨fun h n _ => h n,?_⟩
  intro h n
  have lower := all_sizes_of_check (fun k hk => by
    rw [← h k hk]; exact tower_lower 2 k) n
  obtain ⟨xs,leg,last,len⟩ := (distance_spec 2 n).1 0 1
  have cost := lower 0 1 (by decide) xs leg last
  exact Nat.le_antisymm ((distance_spec 2 n).2 _ (frameFive_transfer n)) (by omega)

theorem counterexample_in_range (fails : ∃ n, distance 2 n ≠ frameFive n) :
    ∃ n, n ≤ 11478429700 ∧ distance 2 n ≠ frameFive n := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨n,bad⟩ := fails
  exact bad (finite_reduction.mpr (fun k hk =>
    Classical.byContradiction (fun ne => neg ⟨k,hk,ne⟩)) n)

end Hanoi.Replay
