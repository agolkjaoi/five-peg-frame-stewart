import HanoiGatherBook
import HanoiReplaySelect

/-! A distance upper bound to a prescribed corner on four pegs.
Check one descending move from every nonterminal board. No distance
or optimality assertion from the hint generator is assumed. -/
namespace Hanoi.Replay.GatherBook
abbrev Row := List (Fin 4)

def index : Row → Nat
  | [] => 0
  | a::as => a.val + 4 * index as

def entry (xs : Row) : Nat :=
  let i := index xs
  ((page (i / 256)) >>> (10 * (i % 256))) % 1024

def price (xs : Row) := entry xs % 32

def limit : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 9
  | 5 => 13
  | _ => 17

def valid (xs : Row) : Bool :=
  let code := entry xs
  let d := code / 128
  let y : Fin 4 := ⟨code / 32 % 4, Nat.mod_lt _ (by decide)⟩
  let x := xs[d]?.getD 0
  decide (code % 32 ≤ limit xs.length) &&
    (xs.all (· == 0) ||
      (decide (d < xs.length) && x != y &&
        (xs.take d).all (fun z => z != x && z != y) &&
        decide (price (xs.set d y) < code % 32)))

def rows : Nat → List Row
  | 0 => [[]]
  | n+1 => (rows n).flatMap fun xs => [0::xs,1::xs,2::xs,3::xs]

def test (n : Nat) := (rows n).all valid

set_option maxHeartbeats 0 in
theorem tests : test 0 && test 1 && test 2 && test 3 && test 4 && test 5 && test 6 := by
  decide +kernel

end Hanoi.Replay.GatherBook
