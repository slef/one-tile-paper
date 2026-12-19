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
#print axioms QuarterTurns.Probe.build
#print axioms QuarterTurns.Probe.Valid.runs
#print axioms QuarterTurns.Grid.iff_solution
#print axioms QuarterTurns.BarVertex.tiling
#print axioms QuarterTurns.Address.Network.implements
#print axioms QuarterTurns.Circuit.reduction
#check QuarterTurns.Circuit.reduction
#print axioms QuarterTurns.Circuit.realization
#check QuarterTurns.Circuit.realization
#print axioms QuarterTurns.Retention.retained
#print axioms QuarterTurns.Retention.periodic_completion
#print axioms QuarterTurns.Periodic.doubly_re
#print axioms QuarterTurns.Periodic.of_undecidable
#check QuarterTurns.Periodic.of_undecidable
#print axioms QuarterTurns.Circuit.undecidable
#check QuarterTurns.Circuit.undecidable
#print axioms QuarterTurns.Periodic.central_of_circuit
#check QuarterTurns.Periodic.central_of_circuit
#print axioms QuarterTurns.Channel.projected_relation
#print axioms QuarterTurns.Channel.copies
#print axioms QuarterTurns.Symbol.plane
#print axioms QuarterTurns.Channel.line_active
#print axioms QuarterTurns.Ordinary.realize
#print axioms QuarterTurns.Ordinary.decode
#print axioms QuarterTurns.Monitor.slices
#print axioms QuarterTurns.ShiftFamily.allowed
#print axioms QuarterTurns.Bundle.decode
#print axioms QuarterTurns.Bundle.Rule.recover
#print axioms QuarterTurns.Bundle.Rule.supply
#print axioms QuarterTurns.Copies.compile
#print axioms QuarterTurns.Bundle.supply
#print axioms QuarterTurns.Copies.quotient
#print axioms QuarterTurns.Copies.one_tile
#print axioms QuarterTurns.Copies.combine
#check QuarterTurns.Copies.combine
#print axioms QuarterTurns.Copies.numerical
#print axioms QuarterTurns.Copies.program
#check QuarterTurns.Copies.program
#print axioms QuarterTurns.FourKey.area
#print axioms QuarterTurns.FourKey.central
#print axioms QuarterTurns.FourKey.checked
#print axioms QuarterTurns.FourKey.Motion.neighbor
#check QuarterTurns.FourKey.Motion.neighbor
#print axioms QuarterTurns.FourKey.grid
#print axioms QuarterTurns.FourKey.proper
#print axioms QuarterTurns.FourKey.reduction
#check QuarterTurns.FourKey.correct
#check QuarterTurns.FourKey.reduction
#print axioms QuarterTurns.FourKey.orthogonal
#print axioms QuarterTurns.FourKey.Mosaic.grid
#print axioms QuarterTurns.FourKey.recover_dense
#print axioms QuarterTurns.FourKey.thicken
#print axioms QuarterTurns.FourKey.euclidean
#check QuarterTurns.FourKey.euclidean
#print axioms QuarterTurns.FourKey.proper_motions
#print axioms QuarterTurns.FourKey.all_motions
#print axioms QuarterTurns.FourKey.output_shape
#print axioms QuarterTurns.FourKey.output_comp
#print axioms QuarterTurns.FourKey.output_correct
#check QuarterTurns.FourKey.output_correct
#print axioms QuarterTurns.FourKey.promise
#check QuarterTurns.FourKey.promise
