import HanoiGatherCheck

/-! Find six affordable ranks in a row with at most four on a peg.
Check consecutive windows, and in the nine-disk case also try ranks
0,1,2,3,5,6. No full nine-disk state space is needed. -/
namespace Hanoi.Replay.GatherBook

def blocked (d : Nat) : Nat → List Row
  | 0 => (rows 6).filter fun xs => decide (d < price xs)
  | n+1 => ((blocked d n).flatMap fun xs => [0::xs,1::xs,2::xs,3::xs]).filter
      fun xs => decide (d < price (xs.take 6))

def across (xs : Row) := xs.take 4 ++ (xs.drop 5).take 2

def crowded (xs : Row) := (List.finRange 4).any fun x => decide (4 < xs.count x)

set_option maxHeartbeats 0 in
theorem eight : (blocked 16 2).all crowded := by decide +kernel

set_option maxHeartbeats 0 in
theorem nine : (blocked 15 3).all (fun xs => crowded xs || decide (price (across xs) ≤ 15)) := by
  decide +kernel

end Hanoi.Replay.GatherBook
