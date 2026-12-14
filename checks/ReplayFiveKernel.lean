import Lean.Replay

/-! Recheck declarations from the five-peg proof in a fresh Init + Std environment.
Run with `lake env lean --run checks/ReplayFiveKernel.lean` after building. -/
open Lean

-- Use general to include the conditional reduction for arbitrary peg counts.
def main (args : List String) : IO Unit := do
  unless args = [] || args = ["general"] do
    throw <| IO.userError "Expected no arguments or general"
  let general := args == ["general"]
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Init }, { module := `Std }] {}
  let root := if general then `HanoiReplayBand else `HanoiReplayFiveExact
  let proof ← importModules (if general then
    #[{ module := root }, { module := `HanoiClearPairs }] else #[{ module := root }]) {}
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
  let more := if general then [`Hanoi.Replay.fork_after, `Hanoi.Replay.Support.suffix,
    `Hanoi.Replay.General.frame_stewart, `Hanoi.Replay.General.prepared_pair,
    `Hanoi.Replay.General.price_of_cases, `Hanoi.Replay.General.six_essential,
    `Hanoi.Replay.General.six_through_seventy, `Hanoi.Replay.General.six_obstruction,
    `Hanoi.Replay.General.exact_of_cases, `Hanoi.Replay.General.finite_tower,
    `Hanoi.Replay.General.finite_essential, `Hanoi.Replay.General.finite_obstruction,
    `Hanoi.Replay.General.Virtual.plant, `Hanoi.Replay.General.Virtual.Ready.fund,
    `Hanoi.Replay.General.Virtual.one_shared, `Hanoi.Replay.General.at_most_one,
    `Hanoi.Replay.General.obstructed, `Hanoi.Replay.General.six_residue,
    `Hanoi.Replay.General.first_six_packet, `Hanoi.Replay.General.local_failure,
    `Hanoi.Replay.General.exact_of_remaining, `Hanoi.Replay.General.exclusive_peg,
    `Hanoi.Replay.General.two_guards, `Hanoi.Replay.General.Obstructed.swap,
    `Hanoi.Replay.General.six_remaining, `Hanoi.Replay.General.single_survivor,
    `Hanoi.Replay.General.second_threshold, `Hanoi.Replay.tower_clip,
    `Hanoi.Replay.same_size, `Hanoi.Replay.same_cell, `Hanoi.EssentialShadows.Excluded.bound,
    `Hanoi.EssentialShadows.fourth_weight_of_cap, `Hanoi.SlotCapacity.fourth_cell,
    `Hanoi.SlotCapacity.six_cell, `Hanoi.SlotCapacity.six_through_70,
    `Hanoi.SlotCapacity.optimal_of_tests, `Hanoi.SlotCapacity.tests_of_prices,
    `Hanoi.SlotCapacity.six_next, `Hanoi.SlotCapacity.six_slack, `Hanoi.SlotCapacity.profile_count,
    `Hanoi.SlotCapacity.six_profiles, `Hanoi.SlotCapacity.tight_count,
    `Hanoi.SlotCapacity.step_at_length, `Hanoi.SlotCapacity.six_first,
    `Hanoi.ParkingExtension.extend, `Hanoi.ParkingExtension.aligned,
    `Hanoi.ParkingExtension.five_two, `Hanoi.ParkingExtension.five_parking_exact,
    `Hanoi.ParkingExtension.six_two,
    `Hanoi.Replay.General.Band.bounds, `Hanoi.Replay.General.Band.shared,
    `Hanoi.Replay.General.band_price, `Hanoi.Replay.General.band_prices,
    `Hanoi.Replay.General.band_tower, `Hanoi.Replay.General.band_failure,
    `Hanoi.Replay.General.six_second_only,
    `Hanoi.ShortTrips.Middle.hit_unique, `Hanoi.ShortTrips.Middle.forbidden,
    `Hanoi.ShortTrips.Middle.four_cycle, `Hanoi.ShortTrips.Middle.bracket_of_four,
    `Hanoi.ShortTrips.Middle.Exceptional.missing, `Hanoi.ShortTrips.Middle.tagged, `Hanoi.ShortTrips.Middle.triangle_bound,
    `Hanoi.ShortTrips.Middle.bounds, `Hanoi.ShortTrips.Middle.full_bounds,
    `Hanoi.ShortTrips.Middle.obstruction, `Hanoi.ShortTrips.Middle.support_capacity,
    `Hanoi.ShortTrips.Middle.support_bounds, `Hanoi.ShortTrips.Middle.necessary,
    `Hanoi.ShortTrips.Middle.offset_obstruction,
    `Hanoi.Replay.Detour.return_bound, `Hanoi.Replay.Detour.four_base,
    `Hanoi.ClearPairs.local_five, `Hanoi.ClearPairs.seven_nonowners,
    `Hanoi.ClearPairs.seven_weight, `Hanoi.ClearPairs.seven_line,
    `Hanoi.ClearPairs.seven_cell, `Hanoi.ClearPairs.seven_through_126] else []
  let targets := [`Hanoi.Replay.five_exact, `Hanoi.Replay.five_essential_exact,
      `Hanoi.Replay.five_frame_stewart, `Hanoi.Replay.five_distance, `Hanoi.Replay.qFive] ++ more
  if general then
    -- Imported modules may independently generate private splitters with
    -- the same display name. Select the full dependency closure of the
    -- requested theorems, including mutual inductives and constructors.
    let mut needed : Std.HashMap Name ConstantInfo := {}
    let mut todo := targets
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      unless base.contains name || needed.contains name do
        let some info := decls[name]? | throw <| IO.userError s!"Missing dependency {name}"
        needed := needed.insert name info
        todo := info.getUsedConstantsAsSet.toList ++ todo
        if let .inductInfo ind := info then
          todo := ind.all ++ ind.ctors ++ todo
    decls := needed
  let checked ← Environment.replay decls base
  for name in targets do
    unless decls.contains name && checked.contains name do
      throw <| IO.userError s!"Missing theorem {name}"
    IO.println s!"Rechecked {name}"
  IO.println s!"Kernel replay succeeded for {decls.size} safe, total declarations beyond Init + Std."
