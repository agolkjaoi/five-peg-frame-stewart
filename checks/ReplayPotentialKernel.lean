import Lean.Replay

/-! Recheck the potential proof and its dependencies on top of
Init and Std. No repository module is part of the base environment. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Init }, { module := `Std }] {}
  let proof ← importModules
    #[{ module := `HanoiPotentialExact }, { module := `HanoiPotentialFormula }] {}
  let targets := [`Hanoi.frameStewart_recurrence, `Hanoi.FrameStewartRecurrence.unique,
    `Hanoi.Replay.AllPegWitness.Potential.gain_attained,
    `Hanoi.Replay.AllPegWitness.Potential.block_formula,
    `Hanoi.Replay.AllPegWitness.Potential.phi_formula,
    `Hanoi.Replay.AllPegWitness.Potential.phi_drop,
    `Hanoi.Replay.AllPegWitness.Potential.upgrade,
    `Hanoi.Replay.AllPegWitness.Potential.frame_stewart_exact,
    `Hanoi.Replay.AllPegWitness.Potential.grosu_exact]
  -- The import of HanoiAllExact is for the public recurrence and its specification.
  -- Reject any use of the old exactness, doubling, or boundary-payment arguments.
  let forbidden := [`Hanoi.frame_stewart_exact, `Hanoi.grosu_exact, `Hanoi.frameStewart_distance,
    `Hanoi.Replay.AllPegWitness.upgrade, `Hanoi.Replay.AllPegWitness.chain_bound,
    `Hanoi.Replay.AllPegWitness.Chain.step, `Hanoi.Replay.AllPegWitness.Bag.project,
    `Hanoi.Replay.AllPegWitness.Pays, `Hanoi.Replay.AllPegWitness.port,
    `Hanoi.Replay.AllPegWitness.Window.delete, `Hanoi.Replay.AllPegWitness.can_pay]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut todo := targets
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if forbidden.contains name || name == `sorryAx || name == `Lean.ofReduceBool then
      throw <| IO.userError s!"Unexpected dependency {name}"
    unless base.contains name || decls.contains name do
      let some info := proof.find? name | throw <| IO.userError s!"Missing dependency {name}"
      if info.isUnsafe || info.isPartial then
        throw <| IO.userError s!"Unsafe or partial dependency {name}"
      if let .axiomInfo _ := info then
        throw <| IO.userError s!"Unexpected axiom {name}"
      decls := decls.insert name info
      todo := info.getUsedConstantsAsSet.toList ++ todo
      if let .inductInfo ind := info then
        todo := ind.all ++ ind.ctors ++ todo
  IO.println s!"Checking {decls.size} declarations beyond Init + Std"
  -- Lean's asynchronous declaration table indexes by the name with
  -- private prefixes removed. Reject clashes before starting replay.
  let mut names : Std.HashMap Name Name := {}
  for (name, _) in decls do
    let key := privateToUserName name
    if let some other := names[key]? then
      throw <| IO.userError s!"Declaration name clash {name} and {other}"
    names := names.insert key name
  let checked ← Environment.replay decls base
  for name in targets do
    unless decls.contains name && checked.contains name do
      throw <| IO.userError s!"Missing theorem {name}"
    IO.println s!"Rechecked {name}"
  IO.println s!"Kernel replay succeeded for {decls.size} safe, total declarations beyond Init + Std."
