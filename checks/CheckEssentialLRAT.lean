import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-! Check a CaDiCaL certificate against the exact DIMACS file supplied to
the solver. The essential-path generator writes a header and one clause
per line. DIMACS variable 1 corresponds to variable 0 in Std.Sat.CNF. -/

open Std.Sat Std.Tactic.BVDecide

private def readCNF (path : System.FilePath) : IO (CNF Nat) := do
  let input ← IO.FS.Handle.mk path .read
  let ["p", "cnf", vars, count] := (← input.getLine).trim.splitOn " "
    | throw (IO.userError "invalid DIMACS header")
  let some vars := vars.toNat? | throw (IO.userError "invalid variable count")
  let some count := count.toNat? | throw (IO.userError "invalid clause count")
  let mut clauses := #[]
  for _ in [:count] do
    let "0" :: tokens := (← input.getLine).trim.splitOn " " |>.reverse
      | throw (IO.userError "unterminated clause")
    let mut clause : CNF.Clause Nat := []
    for token in tokens do
      let some x := token.toInt? | throw (IO.userError "invalid literal")
      if x == 0 || x.natAbs > vars then throw (IO.userError "literal out of range")
      clause := (x.natAbs-1, decide (0 < x)) :: clause
    clauses := clauses.push clause
  if !(← input.getLine).isEmpty then throw (IO.userError "extra lines in DIMACS file")
  return clauses.toList

def main (args : List String) : IO UInt32 := do
  let [input, certificate] := args | throw (IO.userError "expected a DIMACS file and an LRAT file")
  let cnf ← readCNF input
  let proof ← LRAT.loadLRATProof certificate
  if LRAT.check proof cnf then return 0
  throw (IO.userError "LRAT certificate did not verify")
