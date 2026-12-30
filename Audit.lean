import OneTile
import Lean

/-! Run with "lake env lean Audit.lean". Check dependencies of every local
theorem, including private helpers. Print the main hypotheses explicitly. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`OneTile).isPrefixOf mod do continue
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

  -- Audit that every public definition, type, and theorem statement in
  -- OneTile.Abstract depends transitively only on OneTile.Abstract,
  -- Mathlib/Lean, and LeanWang.CoRE.
  let some modIdx := env.getModuleIdx? `OneTile.Abstract
    | throwError "Module OneTile.Abstract not found"
  let modData := env.header.moduleData[modIdx.toNat]!
  let mut visited : NameSet := {}
  let mut worklist : List (Name × Name) := []
  for name in modData.constNames do
    if name.isInternal then continue
    let some info := env.find? name | continue
    for c in info.type.getUsedConstants do
      worklist := (name, c) :: worklist
    if !info.isTheorem then
      if let some val := info.value? then
        for c in val.getUsedConstants do
          worklist := (name, c) :: worklist
  let mut checkedDefs : Nat := 0
  while !worklist.isEmpty do
    let (origin, cur) :: rest := worklist | break
    worklist := rest
    if visited.contains cur then continue
    visited := visited.insert cur
    checkedDefs := checkedDefs + 1
    if (`LeanTrominoes).isPrefixOf cur then
      throwError "OneTile.Abstract declaration {origin} transitively references {cur}"
    if (`OneTile).isPrefixOf cur && !(`OneTile.Abstract).isPrefixOf cur then
      throwError "OneTile.Abstract declaration {origin} transitively references {cur}"
    if let some info := env.find? cur then
      for c in info.type.getUsedConstants do
        if !visited.contains c then worklist := (origin, c) :: worklist
      if !info.isTheorem then
        if let some val := info.value? then
          for c in val.getUsedConstants do
            if !visited.contains c then worklist := (origin, c) :: worklist
  logInfo m!"Audited {checkedDefs} transitive statement/definition dependencies of OneTile.Abstract (clean)"

#print axioms OneTile.tiles_coRE
#print axioms OneTile.Plan.correct
#print axioms OneTile.Batch.combine
#check OneTile.Batch.combine
#print axioms OneTile.Periodic.combine
#print axioms OneTile.Periodic.read
#print axioms OneTile.Layers.Layer.one_tile
#print axioms OneTile.Layers.Layer.Stable.rotations
#print axioms OneTile.Channel.exclusion
#print axioms OneTile.Address.Links.assigned
#print axioms OneTile.Address.Links.share
#print axioms OneTile.Graph.tile_of_bijections
#check OneTile.Layers.Layer.one_tile
#print axioms OneTile.Window.active
#print axioms OneTile.Order.recover
#check OneTile.Compiler.undecidable_of_source
#print OneTile.Compiler
#print axioms OneTile.Numerical.reduction
#check OneTile.Numerical.reduction
#print axioms OneTile.Numerical.output_shape
#print axioms OneTile.Numerical.periodic_windows
#print axioms OneTile.PositionSeed.all_turns
#print axioms OneTile.Parameters.prime_comp
#print axioms OneTile.Queries.Program.computable
#print axioms OneTile.Queries.Program.windows
#print axioms OneTile.Queries.Program.periodic
#print axioms OneTile.Numerical.undecidable_of_source
#check OneTile.Numerical.undecidable_of_source
#print axioms OneTile.PositionSeed.PairData.correct
#print axioms OneTile.PositionSeed.supply_pair
#print axioms OneTile.PositionSeed.PairData.tests_exact
#check OneTile.PositionSeed.PairData.tests_exact
#print axioms OneTile.Source.legal_pr
#print axioms OneTile.Rectangles.bit_pr
#print axioms OneTile.Rectangles.reduction
#check OneTile.Rectangles.reduction
#print axioms OneTile.Rectangles.undecidable
#check OneTile.Rectangles.undecidable
#print axioms OneTile.Probe.build
#print axioms OneTile.Probe.Valid.runs
#print axioms OneTile.Grid.iff_solution
#print axioms OneTile.BarVertex.tiling
#print axioms OneTile.Address.Network.implements
#print axioms OneTile.Circuit.reduction
#check OneTile.Circuit.reduction
#print axioms OneTile.Circuit.realization
#check OneTile.Circuit.realization
#print axioms OneTile.Retention.retained
#print axioms OneTile.Retention.periodic_completion
#print axioms OneTile.Periodic.doubly_re
#print axioms OneTile.Periodic.of_undecidable
#check OneTile.Periodic.of_undecidable
#print axioms OneTile.Circuit.undecidable
#check OneTile.Circuit.undecidable
#print axioms OneTile.Periodic.central_of_circuit
#check OneTile.Periodic.central_of_circuit
#print axioms OneTile.Channel.projected_relation
#print axioms OneTile.Channel.copies
#print axioms OneTile.Symbol.plane
#print axioms OneTile.Channel.line_active
#print axioms OneTile.Ordinary.realize
#print axioms OneTile.Ordinary.decode
#print axioms OneTile.Monitor.slices
#print axioms OneTile.ShiftFamily.allowed
#print axioms OneTile.Bundle.decode
#print axioms OneTile.Bundle.Rule.recover
#print axioms OneTile.Bundle.Rule.supply
#print axioms OneTile.Copies.compile
#print axioms OneTile.Bundle.supply
#print axioms OneTile.Copies.quotient
#print axioms OneTile.Copies.one_tile
#print axioms OneTile.Copies.combine
#check OneTile.Copies.combine
#print axioms OneTile.Copies.numerical
#print axioms OneTile.Copies.program
#check OneTile.Copies.program
#print axioms OneTile.FourKey.area
#print axioms OneTile.FourKey.central
#print axioms OneTile.FourKey.checked
#print axioms OneTile.FourKey.Motion.neighbor
#check OneTile.FourKey.Motion.neighbor
#print axioms OneTile.FourKey.grid
#print axioms OneTile.FourKey.proper
#print axioms OneTile.FourKey.reduction
#check OneTile.FourKey.correct
#check OneTile.FourKey.reduction
#print axioms OneTile.FourKey.orthogonal
#print axioms OneTile.FourKey.Mosaic.grid
#print axioms OneTile.FourKey.recover_dense
#print axioms OneTile.FourKey.thicken
#print axioms OneTile.FourKey.euclidean
#check OneTile.FourKey.euclidean
#print axioms OneTile.FourKey.proper_motions
#print axioms OneTile.FourKey.all_motions
#print axioms OneTile.FourKey.output_shape
#print axioms OneTile.FourKey.output_comp
#print axioms OneTile.FourKey.output_correct
#check OneTile.FourKey.output_correct
#print axioms OneTile.FourKey.promise
#check OneTile.FourKey.promise
#print axioms OneTile.Guard.guarded
#print axioms OneTile.Guard.normalized
#print axioms OneTile.Guard.recover_phase
#print axioms OneTile.Guard.supply_dummy
#print axioms OneTile.Guard.pairConstraint
#print axioms OneTile.Guard.Three.local_iff
#print axioms OneTile.Guard.seedConstraint
#print axioms OneTile.Copies.Constraint.all
#print axioms OneTile.Copies.combine_with
#print axioms OneTile.Copies.numerical_with
#print axioms OneTile.Copies.turn_constraint
#print axioms OneTile.Copies.chosen
#print axioms OneTile.Guard.supportConstraint
#print axioms OneTile.Guard.fires_of_test
#print axioms OneTile.Guard.frame_change
#print axioms OneTile.Guard.address
#print axioms OneTile.Guard.label_phase
#print axioms OneTile.Guard.seed_phase
#print axioms OneTile.Copies.directional
#check OneTile.Copies.directional
#print axioms OneTile.Copies.program_with
#check OneTile.Copies.program_with
#print axioms OneTile.FourKey.counts
#print axioms OneTile.Layers.Layer.join_step
#print axioms OneTile.Core.step
#print axioms OneTile.Background.target
#print axioms OneTile.Circuit.Layout.stable
#print axioms OneTile.Circuit.Layout.loc
#print axioms OneTile.Circuit.Layout.compile
#check OneTile.Circuit.Layout.compile
#print axioms OneTile.Circuit.Layout.canonical
#print axioms OneTile.Circuit.Layout.live_frame
#print axioms OneTile.Circuit.Layout.affine
#check OneTile.Circuit.Layout.affine
#print axioms OneTile.WindowTest.Slot.decode
#print axioms OneTile.WindowTest.Slot.realize
#print axioms OneTile.AuxActivity.Seed.fires
#print axioms OneTile.Circuit.Layout.change
#print axioms OneTile.Circuit.Layout.Book.forced
#print axioms OneTile.Circuit.Layout.Book.compile
#print axioms OneTile.Circuit.Layout.Book.planes
#print axioms OneTile.Circuit.Layout.Book.wire_equal
#print axioms OneTile.Circuit.Layout.Book.compile_wires
#print axioms OneTile.Circuit.Layout.Book.signals_iff
#check OneTile.Circuit.Layout.Book.signals_iff
#print axioms OneTile.Circuit.Layout.Book.function_of
#print axioms OneTile.Circuit.Layout.VertexTests.read_vertices
#print axioms OneTile.Circuit.Layout.VertexTests.compile
#print axioms OneTile.Circuit.Layout.VertexTests.skeleton
#print axioms OneTile.PositionActivity.Seed.fires
#print axioms OneTile.Circuit.Layout.Pos.activity
#print axioms OneTile.Circuit.Layout.Book.enabled
#print axioms OneTile.Circuit.Layout.VertexTests.implement_quiet
#print axioms OneTile.Circuit.Layout.VertexTests.augment
#print axioms OneTile.Circuit.Layout.VertexTests.positions
#check OneTile.Circuit.Layout.VertexTests.positions
#print axioms OneTile.Circuit.Layout.VertexTests.on_line
#print axioms OneTile.Circuit.Layout.VertexTests.implement_selectors
#print axioms OneTile.Circuit.Layout.VertexTests.hits
#print axioms OneTile.Circuit.Layout.VertexTests.checked_of_runs
#print axioms OneTile.Circuit.Layout.VertexTests.with_selectors
#check OneTile.Circuit.Layout.VertexTests.with_selectors
#print axioms OneTile.Circuit.Layout.VertexTests.implement_runs
#print axioms OneTile.Circuit.Layout.VertexTests.permitted
#print axioms OneTile.Circuit.Layout.VertexTests.probe_of_flags
#print axioms OneTile.Circuit.Layout.VertexTests.probe_at
#print axioms OneTile.Circuit.Layout.VertexTests.recover_checks
#print axioms OneTile.Circuit.Layout.VertexTests.sound
#print axioms OneTile.Circuit.Layout.VertexTests.compile_full
#check OneTile.Circuit.Layout.VertexTests.compile_full
#print axioms OneTile.WindowTest.Slot.turns
#print axioms OneTile.Circuit.Layout.Forward.basic
#print axioms OneTile.Circuit.Layout.Forward.construct
#print axioms OneTile.Circuit.Layout.Forward.valid_card
#print axioms OneTile.Circuit.Layout.Forward.tiled
#print axioms OneTile.Circuit.Layout.Forward.guards
#print axioms OneTile.Circuit.Layout.Forward.displays
#print axioms OneTile.Circuit.Layout.Forward.plane_records
#print axioms OneTile.Circuit.Layout.Forward.controls
#print axioms OneTile.Circuit.Layout.Forward.comparisons
#print axioms OneTile.Circuit.Layout.Forward.complete_of_batches
#print axioms OneTile.Circuit.Layout.Forward.control_pass
#print axioms OneTile.Circuit.Layout.Forward.comparison_pass
#print axioms OneTile.Circuit.Layout.Forward.position_pass
#print axioms OneTile.Circuit.Layout.Forward.complete
#print axioms OneTile.Circuit.Layout.Forward.equivalence
#print axioms OneTile.Circuit.Layout.Forward.compile_circuit
#check OneTile.Circuit.Layout.Forward.compile_circuit
#print axioms OneTile.Mask.total
#check OneTile.Mask.total
#print axioms OneTile.Mask.sound
#check OneTile.Mask.sound
#print axioms OneTile.Mask.check_pr
#check OneTile.Mask.check_pr
#print axioms OneTile.Mask.reduction
#check OneTile.Mask.reduction
#print axioms OneTile.Mask.source_tiles
#check OneTile.Mask.source_tiles
#print axioms OneTile.Mask.symmetric_reduction
#check OneTile.Mask.symmetric_reduction
#print axioms OneTile.Mask.complete_of_source
#check OneTile.Mask.complete_of_source
#print axioms OneTile.Mask.undecidable_of_source
#check OneTile.Mask.undecidable_of_source
#print axioms OneTile.Mask.central_of_source
#check OneTile.Mask.central_of_source
#print axioms OneTile.central_reduction
#check OneTile.central_reduction
#print axioms OneTile.central_promise_of_source
#print axioms OneTile.FourKey.proper_of_source
#print axioms OneTile.FourKey.all_of_source
#print axioms OneTile.FourKey.recover_periodic_dense
#print axioms OneTile.FourKey.recover_single_period_dense
#print axioms OneTile.FourKey.double_period_of_single_period
#print axioms OneTile.FourKey.gridSnap_iff
#print axioms OneTile.FourKey.planeTiles_coRE_of_translationInvariant
#print axioms OneTile.RealBridge.realTiles_coRE
#print axioms OneTile.RealBridge.real_no_period
#print axioms OneTile.Abstract.tiling_coRE_complete
#check OneTile.Abstract.tiling_coRE_complete
#print axioms OneTile.Abstract.tiling_undecidable
#check OneTile.Abstract.tiling_undecidable
#print axioms OneTile.Abstract.central_tiling_coRE_complete
#check OneTile.Abstract.central_tiling_coRE_complete
#print axioms OneTile.Abstract.central_tiling_undecidable
#check OneTile.Abstract.central_tiling_undecidable
#print axioms OneTile.Abstract.aperiodic_tile
#check OneTile.Abstract.aperiodic_tile
#print axioms OneTile.Abstract.real_tiling_coRE_complete
#check OneTile.Abstract.real_tiling_coRE_complete
#print axioms OneTile.Abstract.central_real_tiling_coRE_complete
#check OneTile.Abstract.central_real_tiling_coRE_complete
#print axioms OneTile.Abstract.central_real_tiling_coRE_hard
#check OneTile.Abstract.central_real_tiling_coRE_hard
#print axioms OneTile.Abstract.central_real_tiling_undecidable
#check OneTile.Abstract.central_real_tiling_undecidable
#print axioms OneTile.Abstract.real_aperiodic_tile
#check OneTile.Abstract.real_aperiodic_tile
#print axioms OneTile.Abstract.two_tile_trans_coRE_complete
#check OneTile.Abstract.two_tile_trans_coRE_complete
#print axioms OneTile.Abstract.central_two_tile_trans_coRE_complete
#check OneTile.Abstract.central_two_tile_trans_coRE_complete
#print axioms OneTile.Abstract.two_tile_real_trans_coRE_complete
#check OneTile.Abstract.two_tile_real_trans_coRE_complete
#print axioms OneTile.Abstract.central_two_tile_real_trans_coRE_complete
#check OneTile.Abstract.central_two_tile_real_trans_coRE_complete
#print axioms OneTile.Abstract.two_tile_aperiodic
#check OneTile.Abstract.two_tile_aperiodic
