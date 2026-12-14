import HanoiReplaySeven

namespace Hanoi.Replay.General
open Essential Propagation

theorem sixth_knot : start 3 (2+4) = 126 := by
  have h := SixCutoff.start_six 6
  rw [FrameLevels.tet_formula] at h
  change start 3 6 = _
  omega

theorem sixth_constant : K 3 2 = 365 := by
  have h := exact_constant 3 2
  have s := SixCutoff.start_six 5
  have b := SixCutoff.base_six 4
  rw [FrameLevels.tet_formula] at s b
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reducePow] at s b
  change 4*K 3 2 + base 3 5 + 2*3+5 = 2^5*start 3 5 at h
  omega

/-- The initial price supplies the line through 70. The tail only
needs its own supporting line on the remaining part of its first cell. -/
theorem six_from_six
    (first : Price 3 0) (prices : ∀ t, 2 ≤ t → Price 3 t)
    (finite : ∀ m, 71 ≤ m → m ≤ 126 → ∀ W : Word 6, Plays m W →
      8*m ≤ W.length + 365)
    (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  refine fs_of_tail_lines (i := 2) (t₀ := 2) (support_from_tail prices ?_) n
  intro m hm W play
  rw [sixth_knot] at hm
  rw [sixth_constant]
  by_cases lo : 71 ≤ m
  · exact finite m lo hm W play
  obtain ⟨c,xs,leg,all,rfl⟩ := play
  have h := line 3 1 (fun j hj => by
    have : j = 0 := by omega
    rwa [this])
    c xs leg all
  rw [first_constant] at h
  rw [length_word]
  change 4*m ≤ _ at h
  change 8*m ≤ _
  omega

end Hanoi.Replay.General
