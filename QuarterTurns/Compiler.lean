import QuarterTurns.Source
import Mathlib.Computability.Halting

/-! Composition interface. No instance of Compiler is asserted here.
The computability condition concerns the actual list of lattice cells
and spacing. It does not impose an encoding on proof data. -/

namespace QuarterTurns
open Square Reduction Lift Function

structure Plan where
  G : Type
  [group : AddCommGroup G]
  [finiteG : Fintype G]
  π : Cell →+ G
  onto : Surjective π
  I : Type
  [finiteI : Fintype I]
  tests : Family π I
  basisFinite : tests.basis.Finite
  A : Type
  [finiteA : Fintype A]
  mask : Mask A
  d : ℤ
  positive : 0 < d
  lifted : Realizes tests mask d
  lifts : A → Shape
  bars : ∀ a, HasBars (mask.U a) (lifts a) d
  rotate : ∀ a, ∃ b, mask.W b = D (mask.W a) ∧ ∀ x ∈ lifts a, J x ∈ lifts b
  order : List A
  enumerates : ∀ a, a ∈ order

attribute [instance] Plan.group Plan.finiteG Plan.finiteI Plan.finiteA

namespace Plan

def data (p : Plan) : Shape × ℤ :=
  (assemble p.mask p.lifts p.order, p.mask.m*p.d)

def tile (p : Plan) := triple p.data.1 p.data.2

theorem symmetry (p : Plan) : Invariant p.data.1 :=
  invariant_of_rotation (assemble_correct p.mask p.lifts p.order p.enumerates) p.rotate

theorem correct (p : Plan) : Tiles p.tile ↔ p.tests.FiniteTests p.d :=
  one_tile_iff_tests p.onto p.lifted (assemble_correct _ _ _ p.enumerates)
    p.bars p.symmetry

theorem central_tile (p : Plan) (x : Cell) :
    (1-x.1,1-x.2) ∈ p.tile ↔ x ∈ p.tile := central p.symmetry _ x

end Plan

/-- The outstanding construction. A compiler must also handle malformed
prefills, e.g. by selecting a fixed unsatisfiable family of tests. -/
structure Compiler where
  plan : Source.Input → Plan
  effective : Computable (fun i => (plan i).data)
  encode : ∀ i, Source.Problem i → (plan i).tests.FiniteTests (plan i).d
  decode : ∀ i, (plan i).tests.FiniteTests (plan i).d → Source.Problem i

theorem undecidable_of_complete (complete : LeanWang.CoREComplete Tiles) :
    ¬ ComputablePred Tiles := by
  intro dec
  have neg : LeanWang.CoREPred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) :=
    (ComputablePred.halting_problem_re 0).of_eq (fun _ => not_not.symm)
  have he := ComputablePred.computable_of_manyOneReducible
    (complete.2 _ neg) dec
  exact ComputablePred.halting_problem 0 (he.not.of_eq fun _ => not_not)

namespace Compiler
variable (C : Compiler)

theorem computable : Computable (fun i => (C.plan i).tile) :=
  triple_primrec.to_comp.comp C.effective

include C

theorem reduction : Source.Problem ≤₀ Tiles :=
  ⟨_,C.computable,fun i => (show Source.Problem i ↔ (C.plan i).tests.FiniteTests (C.plan i).d
    from ⟨C.encode i,C.decode i⟩).trans (C.plan i).correct.symm⟩

theorem complete_of_source (source : LeanWang.CoREHard Source.Problem) :
    LeanWang.CoREComplete Tiles :=
  ⟨tiles_coRE,fun p hp => (source p hp).trans C.reduction⟩

theorem undecidable_of_source (source : LeanWang.CoREHard Source.Problem) :
    ¬ ComputablePred Tiles :=
  undecidable_of_complete (C.complete_of_source source)

end Compiler
end QuarterTurns
