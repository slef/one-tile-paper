import QuarterTurns.Hardness
import Lean

/-! Reject any additional axiom inherited along the source reduction,
including unchecked computation or placeholders. -/
open Lean QuarterTurns

run_cmd do
  for name in #[``drawing_to_symmetric_tile, ``source_hard, ``tiles_coREComplete, ``tiles_undecidable,
      ``central_undecidable, ``central_no_double_period, ``FourKey.rotations_undecidable,
      ``FourKey.isometries_undecidable, ``FourKey.symmetric_undecidable] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Checked {name} with axioms {deps}"

#check drawing_to_symmetric_tile
#check source_hard
#check tiles_coREComplete
#check tiles_undecidable
#check central_undecidable
#check central_no_double_period
#check FourKey.rotations_undecidable
#check FourKey.isometries_undecidable
#check FourKey.symmetric_undecidable
