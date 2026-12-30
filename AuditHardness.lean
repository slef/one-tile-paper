import OneTile.Hardness
import OneTile.Abstract
import Lean

/-! Reject any additional axiom inherited along the source reduction,
including unchecked computation or placeholders. Also audit that every
public definition, type, and theorem statement in `OneTile.Abstract`
depends transitively only on `OneTile.Abstract`, Mathlib/Lean, and
`LeanWang.CoRE` (never on implementation modules in `OneTile` or
`LeanTrominoes`). -/
open Lean OneTile

run_cmd do
  let env ← getEnv
  -- 1. Axiom check on Hardness and Abstract theorems.
  for name in #[``drawing_to_symmetric_tile, ``source_hard, ``tiles_coREComplete, ``tiles_undecidable,
      ``central_undecidable, ``central_no_double_period, ``FourKey.rotations_undecidable,
      ``FourKey.isometries_undecidable, ``FourKey.symmetric_undecidable,
      ``OneTile.Abstract.tiling_coRE_complete, ``OneTile.Abstract.tiling_undecidable,
      ``OneTile.Abstract.central_tiling_coRE_complete, ``OneTile.Abstract.central_tiling_undecidable,
      ``OneTile.Abstract.aperiodic_tile, ``OneTile.Abstract.real_tiling_coRE_complete,
      ``OneTile.Abstract.central_real_tiling_coRE_complete,
      ``OneTile.Abstract.central_real_tiling_coRE_hard,
      ``OneTile.Abstract.central_real_tiling_undecidable,
      ``OneTile.Abstract.real_aperiodic_tile,
      ``OneTile.Abstract.two_tile_trans_coRE_complete,
      ``OneTile.Abstract.central_two_tile_trans_coRE_complete,
      ``OneTile.Abstract.two_tile_real_trans_coRE_complete,
      ``OneTile.Abstract.central_two_tile_real_trans_coRE_complete,
      ``OneTile.Abstract.two_tile_aperiodic] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Checked {name} with axioms {deps}"

  -- 2. Transitive dependency audit of OneTile.Abstract statements & definitions.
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

#check drawing_to_symmetric_tile
#check source_hard
#check tiles_coREComplete
#check tiles_undecidable
#check central_undecidable
#check central_no_double_period
#check FourKey.rotations_undecidable
#check FourKey.isometries_undecidable
#check FourKey.symmetric_undecidable
#check OneTile.Abstract.tiling_coRE_complete
#check OneTile.Abstract.tiling_undecidable
#check OneTile.Abstract.central_tiling_coRE_complete
#check OneTile.Abstract.central_tiling_undecidable
#check OneTile.Abstract.aperiodic_tile
#check OneTile.Abstract.real_tiling_coRE_complete
#check OneTile.Abstract.central_real_tiling_coRE_complete
#check OneTile.Abstract.central_real_tiling_coRE_hard
#check OneTile.Abstract.central_real_tiling_undecidable
#check OneTile.Abstract.real_aperiodic_tile
#check OneTile.Abstract.two_tile_trans_coRE_complete
#check OneTile.Abstract.central_two_tile_trans_coRE_complete
#check OneTile.Abstract.two_tile_real_trans_coRE_complete
#check OneTile.Abstract.central_two_tile_real_trans_coRE_complete
#check OneTile.Abstract.two_tile_aperiodic
