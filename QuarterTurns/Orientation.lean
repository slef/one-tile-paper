import QuarterTurns.Promise
import LeanTrominoes.Tiling.Completion.CompletionIOrientationComputability

/-! Each well-formed periodic orthogonal drawing compiles to a nonempty
centrally symmetric shape. The map is total even on malformed drawings. -/
namespace QuarterTurns
open LeanTrominoes LeanTrominoes.CompletionPattern.IBricks

theorem drawing_to_symmetric_tile :
    ∃ f : Gadget.PeriodicOrthogonalDrawing → Shape, Computable f ∧ ∀ d,
      CentralShape (f d) ∧ (d.IsWellFormed → (d.HasOrientation ↔ Tiles (f d))) := by
  obtain ⟨f,comp,ok⟩ := Mask.symmetric_reduction
  refine ⟨_,comp.comp compileDrawing_computable,fun d => ⟨(ok (compileDrawing d)).2,fun wf => ?_⟩⟩
  exact (compileDrawing_correct d wf).symm.trans (ok _).1

end QuarterTurns
