import QuarterTurns.Euclidean
import QuarterTurns.KeyReduction
import QuarterTurns.CircuitReduction

/-! The numerical compiler with the chiral replacement, including a
promise of central symmetry on every input. -/
namespace QuarterTurns.FourKey
open LeanTrominoes.Computability

noncomputable def output (p : Numerical.Data) := replace (Numerical.output p)

def Symmetric (s : Shape) :=
  s ≠ [] ∧ ∀ x : Cell, (59,59) - x ∈ s ↔ x ∈ s

theorem output_comp : Computable output := replace_pr.to_comp.comp Numerical.output_comp

theorem output_shape (p : Numerical.Data) : Symmetric (output p) := by
  obtain ⟨ne,symm⟩ := Numerical.output_shape p
  constructor
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    have e : scale x + (7,2) ∈ output p :=
      (mem_replace _ _).mpr ⟨_,hx,_,wall.1,rfl⟩
    exact List.ne_nil_of_mem e
  · exact central (c := (1,1)) symm

theorem output_correct {allowed : Set Frame} (adm : AdmitsGrid allowed) (p : Numerical.Data) :
    Numerical.Problem p ↔ GridTiles (output p) ∧ PlaneTiles allowed (output p) := by
  rw [← Numerical.output_correct,output,← correct,← euclidean adm,and_self]

theorem numerical {allowed : Set Frame} (adm : AdmitsGrid allowed) :
    Numerical.Problem ≤₀ PlaneTiles allowed :=
  ⟨output,output_comp,fun p => (Numerical.output_correct p).symm.trans (euclidean adm _)⟩

/-- Even an algorithm which is required to be correct only on nonempty,
centrally symmetric shapes would decide the source problem. -/
theorem promise {allowed : Set Frame} (adm : AdmitsGrid allowed)
    (encode : Circuit.Problem ≤₀ Numerical.Problem)
    (source : LeanWang.CoREHard Source.Problem)
    (D : Shape → Prop) (agree : ∀ s, Symmetric s → (D s ↔ PlaneTiles allowed s)) :
    ¬ ComputablePred D := by
  have r : Numerical.Problem ≤₀ D := by
    refine ⟨output,output_comp,fun p => ?_⟩
    rw [agree _ (output_shape p),output,← euclidean adm,Numerical.output_correct]
  intro dec
  have back : Tiles ≤₀ Circuit.Problem := Circuit.hard source _ tiles_coRE
  exact Circuit.undecidable encode source
    (ComputablePred.computable_of_manyOneReducible (back.trans (encode.trans r)) dec)

end QuarterTurns.FourKey
