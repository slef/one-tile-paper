import QuarterTurns.MaskReduction
import QuarterTurns.PlaneOutput

/-! Any decision procedure correct on the symmetric outputs would decide
the source problem, even if it gives arbitrary answers elsewhere. -/
namespace QuarterTurns

def CentralShape (s : Shape) : Prop :=
  s ≠ [] ∧ ∀ x : Cell, (1-x.1,1-x.2) ∈ s ↔ x ∈ s

theorem central_reduction (D : Shape → Prop)
    (agree : ∀ s, CentralShape s → (D s ↔ Tiles s)) :
    Source.Problem ≤₀ D := by
  obtain ⟨f,comp,ok⟩ := Mask.symmetric_reduction
  exact ⟨f,comp,fun i => (ok i).1.trans (agree _ (ok i).2).symm⟩

theorem central_promise_of_source (source : LeanWang.CoREHard Source.Problem)
    (D : Shape → Prop) (agree : ∀ s, CentralShape s → (D s ↔ Tiles s)) :
    ¬ ComputablePred D := by
  intro dec
  have r := (source Tiles tiles_coRE).trans (central_reduction D agree)
  exact Mask.undecidable_of_source source
    (ComputablePred.computable_of_manyOneReducible r dec)

namespace FourKey

theorem proper_of_source (source : LeanWang.CoREHard Source.Problem) :
    ¬ ComputablePred (PlaneTiles properFrames) :=
  fun dec => Mask.undecidable_of_source source
    (ComputablePred.computable_of_manyOneReducible proper_motions dec)

theorem all_of_source (source : LeanWang.CoREHard Source.Problem) :
    ¬ ComputablePred (PlaneTiles Set.univ) :=
  fun dec => Mask.undecidable_of_source source
    (ComputablePred.computable_of_manyOneReducible all_motions dec)

end FourKey
end QuarterTurns
