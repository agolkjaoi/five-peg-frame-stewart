import Lean.Replay

/-! Recheck declarations from the five-peg proof in a fresh Init + Std environment.
Run with `lake env lean --run checks/ReplayFiveKernel.lean` after building. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Init }, { module := `Std }] {}
  let proof ← importModules #[{ module := `HanoiReplayFiveExact }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for (name, info) in proof.constants do
    -- Match Lean.Environment.replay. Unsafe compiler specializations
    -- have no place in the fresh environment used for checking proofs.
    if !base.contains name && !info.isUnsafe && !info.isPartial then
      if let .axiomInfo _ := info then
        throw <| IO.userError s!"Unexpected axiom {name}"
      if info.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Unexpected sorryAx in {name}"
      decls := decls.insert name info
  let checked ← Environment.replay decls base
  for name in [`Hanoi.Replay.five_exact, `Hanoi.Replay.five_essential_exact,
      `Hanoi.Replay.five_frame_stewart, `Hanoi.Replay.five_distance, `Hanoi.Replay.qFive] do
    unless decls.contains name && checked.contains name do
      throw <| IO.userError s!"Missing theorem {name}"
    IO.println s!"Rechecked {name}"
  IO.println s!"Kernel replay succeeded for {decls.size} safe, total declarations beyond Init + Std."
