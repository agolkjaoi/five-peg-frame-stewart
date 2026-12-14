import HanoiReplaySlopes

namespace Hanoi.Replay.General
open Essential Propagation

theorem seven_knot : start 3 (3+4) = 210 := by
  have h := SixCutoff.start_six 7
  rw [FrameLevels.tet_formula] at h
  change start 3 7 = _
  omega

theorem seven_constant : K 3 3 = 1373 := by
  have h := exact_constant 3 3
  have s := SixCutoff.start_six 6
  have b := SixCutoff.base_six 5
  rw [FrameLevels.tet_formula] at s b
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reducePow] at s b
  change 4*K 3 3 + base 3 6 + 2*3+5 = 2^6*start 3 6 at h
  omega

theorem first_constant : K 3 1 = 85 := by
  have h := exact_constant 3 1
  have s := SixCutoff.start_six 4
  have b := SixCutoff.base_six 3
  rw [FrameLevels.tet_formula] at s b
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reducePow] at s b
  change 4*K 3 1 + base 3 4 + 2*3+5 = 2^4*start 3 4 at h
  omega

/-- The initial price supplies the line through 107. The tail only
needs its own supporting line on the remaining part of its first cell. -/
theorem six_from_seven
    (first : Price 3 0) (prices : ∀ t, 3 ≤ t → Price 3 t)
    (finite : ∀ m, 108 ≤ m → m ≤ 210 → ∀ W : Word 6, Plays m W →
      16*m ≤ W.length + 1373)
    (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  refine fs_of_tail_lines (i := 2) (t₀ := 3) (support_from_tail prices ?_) n
  intro m hm W play
  rw [seven_knot] at hm
  rw [seven_constant]
  by_cases lo : 108 ≤ m
  · exact finite m lo hm W play
  obtain ⟨c,xs,leg,all,rfl⟩ := play
  have h := line 3 1 (fun j hj => by
    have : j = 0 := by omega
    rwa [this])
    c xs leg all
  rw [first_constant] at h
  rw [length_word]
  change 4*m ≤ _ at h
  change 16*m ≤ _
  omega

end Hanoi.Replay.General
