import HanoiFreeTransport

/-! Decode the certificate emitted by checks/free-slots-cover.c.
Row counts, layer numbers and arithmetic in the generator are not
trusted. The checker fixes the root mask and the bound independently. -/
namespace Hanoi.FreeSlots

def fields (s : String) : List Nat :=
  (s.trim.splitOn " ").filterMap String.toNat?

def row? (s : String) : Option Row :=
  match s.splitOn ":" with
  | [a,b] => some (fields a,fields b)
  | _ => none

def decode (s : String) : List Layer :=
  ((s.splitOn "\n5 ").drop 1).map fun block =>
    ((block.splitOn "\n").drop 1).filterMap row?

def validFive (s : String) := check 10 20 [31] (decode s)

theorem five_of_certificate (four : Bound [15] 10) (s : String)
    (ok : validFive s = true) : SlotCapacity.FiveCap := by
  have price := prices 10 (by decide) (fun _ => four)
  apply five_cap
  intro n live
  exact check_bound price (by decide : 20 ≤ 32) ok live

end Hanoi.FreeSlots
