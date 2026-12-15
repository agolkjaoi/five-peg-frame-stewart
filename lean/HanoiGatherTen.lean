import HanoiGatherSelect

/-! With ten one-move disks from at most four copies of any peg,
one of the consecutive windows or one of two skipped windows
costs at most fourteen moves to gather. -/
namespace Hanoi.Replay.GatherBook

def jump (xs : Row) := xs.take 3 ++ (xs.drop 5).take 3

set_option maxHeartbeats 0 in
theorem ten : (blocked 14 4).all (fun xs =>
    crowded xs || decide (price (across xs) ≤ 14) || decide (price (jump xs) ≤ 14)) := by
  decide +kernel

theorem jump_sub (xs : Row) : (jump xs).Sublist xs := by
  have s := (List.take_sublist 3 (xs.drop 5)).trans (show (xs.drop 5).Sublist (xs.drop 3)
    from by simpa [List.drop_drop] using List.drop_sublist 2 (xs.drop 3))
  have a := s.append_left (xs.take 3)
  rw [List.take_append_drop] at a
  exact a

theorem six_from_ten {xs : Row} (len : xs.length = 10) (cap : ∀ a, xs.count a ≤ 4) :
    FindSix xs 14 := by
  apply Classical.byContradiction
  intro fail
  have full := List.all_eq_true.mp ten xs (expensive 4 14 len fail)
  rcases Bool.or_eq_true_iff.mp full with h|skip
  · rcases Bool.or_eq_true_iff.mp h with bad|cheap
    · obtain ⟨a,_,big⟩ := List.any_eq_true.mp bad
      exact Nat.not_lt_of_ge (cap a) (of_decide_eq_true big)
    exact fail ⟨_,across_sub xs,by simp [across,len]; decide,of_decide_eq_true cheap⟩
  exact fail ⟨_,jump_sub xs,by simp [jump,len]; decide,of_decide_eq_true skip⟩

end Hanoi.Replay.GatherBook
