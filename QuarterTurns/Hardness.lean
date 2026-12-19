import QuarterTurns.Orientation
import LeanTrominoes.Tiling.Completion.CompletionIHardness

/-! Unconditional consequences of periodic straight-tromino completion
hardness. Build this module separately to include the full source proof. -/
namespace QuarterTurns

theorem source_hard : LeanWang.CoREHard Source.Problem :=
  LeanTrominoes.CompletionPattern.IBricks.iCompletion_coREHard

/-- Input is a finite list of lattice cells. Each placement uses a
translation and one of the four rotations, without reflections. -/
theorem tiles_coREComplete : LeanWang.CoREComplete Tiles :=
  Mask.complete_of_source source_hard

theorem tiles_undecidable : ¬ ComputablePred Tiles :=
  Mask.undecidable_of_source source_hard

/-- Even a total predicate correct only on nonempty shapes symmetric
about (1/2,1/2) cannot be computable. -/
theorem central_undecidable (D : Shape → Prop)
    (agree : ∀ s, CentralShape s → (D s ↔ Tiles s)) : ¬ ComputablePred D :=
  central_promise_of_source source_hard D agree

/-- There is a tileable centrally symmetric shape with no doubly
periodic tiling. This statement concerns two independent periods. -/
theorem central_no_double_period :
    ∃ s : Shape, CentralShape s ∧ Tiles s ∧ ¬ Periodic.Independent s := by
  obtain ⟨s,ne,sym,yes,no⟩ := Mask.central_of_source source_hard
  exact ⟨s,⟨ne,sym⟩,yes,no⟩

namespace FourKey

theorem rotations_undecidable : ¬ ComputablePred (PlaneTiles properFrames) :=
  proper_of_source source_hard

theorem isometries_undecidable : ¬ ComputablePred (PlaneTiles Set.univ) :=
  all_of_source source_hard

theorem symmetric_undecidable {allowed : Set Frame} (adm : AdmitsGrid allowed)
    (D : Shape → Prop) (agree : ∀ s, Symmetric s → (D s ↔ PlaneTiles allowed s)) :
    ¬ ComputablePred D :=
  promise adm Mask.reduction source_hard D agree

end FourKey
end QuarterTurns
