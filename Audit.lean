import QuarterTurns
import Lean

/-! Run with "lake env lean Audit.lean". Check dependencies of every local
theorem, including private helpers. Print the main hypotheses explicitly. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`QuarterTurns).isPrefixOf mod do continue
    mods := mods + 1
    for name in data.constNames do
      let some info := env.find? name | continue
      if info.isAxiom then throwError "Local axiom {name}"
      unless info.isTheorem do continue
      count := count + 1
      for ax in ← Lean.collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
  if count == 0 then throwError "No local theorems found"
  logInfo m!"Checked {count} theorem declarations across {mods} modules"

#print axioms QuarterTurns.tiles_coRE
#print axioms QuarterTurns.Plan.correct
#print axioms QuarterTurns.Batch.combine
#check QuarterTurns.Batch.combine
#print axioms QuarterTurns.Periodic.combine
#print axioms QuarterTurns.Periodic.read
#print axioms QuarterTurns.Layers.Layer.one_tile
#print axioms QuarterTurns.Layers.Layer.Stable.rotations
#print axioms QuarterTurns.Channel.exclusion
#print axioms QuarterTurns.Address.Links.assigned
#print axioms QuarterTurns.Address.Links.share
#print axioms QuarterTurns.Graph.tile_of_bijections
#check QuarterTurns.Layers.Layer.one_tile
#print axioms QuarterTurns.Window.active
#print axioms QuarterTurns.Order.recover
#check QuarterTurns.Compiler.undecidable_of_source
#print QuarterTurns.Compiler
#print axioms QuarterTurns.Numerical.reduction
#check QuarterTurns.Numerical.reduction
#print axioms QuarterTurns.Numerical.output_shape
#print axioms QuarterTurns.Numerical.periodic_windows
#print axioms QuarterTurns.PositionSeed.all_turns
#print axioms QuarterTurns.Parameters.prime_comp
#print axioms QuarterTurns.Queries.Program.computable
#print axioms QuarterTurns.Queries.Program.windows
#print axioms QuarterTurns.Queries.Program.periodic
#print axioms QuarterTurns.Numerical.undecidable_of_source
#check QuarterTurns.Numerical.undecidable_of_source
#print axioms QuarterTurns.PositionSeed.PairData.correct
#print axioms QuarterTurns.PositionSeed.supply_pair
#print axioms QuarterTurns.PositionSeed.PairData.tests_exact
#check QuarterTurns.PositionSeed.PairData.tests_exact
#print axioms QuarterTurns.Source.legal_pr
#print axioms QuarterTurns.Rectangles.bit_pr
#print axioms QuarterTurns.Rectangles.reduction
#check QuarterTurns.Rectangles.reduction
#print axioms QuarterTurns.Rectangles.undecidable
#check QuarterTurns.Rectangles.undecidable
