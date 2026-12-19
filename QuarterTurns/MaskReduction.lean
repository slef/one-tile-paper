import QuarterTurns.MaskEffective
import QuarterTurns.MaskTotal
import QuarterTurns.PeriodicSearch

/-! A uniform reduction by search for a finite compilation certificate. -/
namespace QuarterTurns.Mask
open Certificate LeanTrominoes.Computability

def Verified (d : Rectangles.Data) (w : Proof) : Prop :=
  if 6 ≤ d.1 ∧ 3 ∣ d.1 then Check d w else w.1 = Numerical.impossible

theorem admissible : PrimrecPred (fun d : Rectangles.Data => 6 ≤ d.1 ∧ 3 ∣ d.1) :=
  (Primrec.nat_le.comp (Primrec.const 6) Primrec.fst).and
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 3))
      (Primrec.const 0)).of_eq (fun _ => Nat.dvd_iff_mod_eq_zero.symm))

theorem verified_pr : PrimrecRel Verified := by
  unfold PrimrecRel Verified
  exact PR.branch (admissible.comp Primrec.fst) check_pr
    (Primrec.eq.comp (PR.fst Primrec.snd) (Primrec.const Numerical.impossible))

theorem verified_total (d : Rectangles.Data) : ∃ w, Verified d w := by
  rcases d with ⟨N,l⟩
  by_cases h : 6 ≤ N ∧ 3 ∣ N
  · have : NeZero N := ⟨by omega⟩
    obtain ⟨w,hw⟩ := total N l
    exact ⟨w,(ite_eq_left h).mpr hw⟩
  · exact ⟨(Numerical.impossible,[],[],[],[]),(ite_eq_right h).mpr rfl⟩

theorem reduction : Circuit.Problem ≤₀ Numerical.Problem := by
  obtain ⟨f,comp,ok⟩ := total_search verified_pr verified_total
  refine ⟨fun d => (f d).1, Computable.fst.comp comp, ?_⟩
  intro d
  have hw := ok d
  unfold Verified at hw
  split at hw
  · rename_i h
    exact sound h.1 h.2 hw
  · rename_i h
    change Circuit.Problem d ↔ Numerical.Problem (f d).1
    rw [hw]
    exact iff_of_false (fun p => h ⟨p.1,p.2.1⟩) Numerical.unsat

theorem source_reduction : Source.Problem ≤₀ Numerical.Problem :=
  Circuit.reduction.trans reduction

theorem source_tiles : Source.Problem ≤₀ Tiles :=
  source_reduction.trans Numerical.reduction

theorem symmetric_reduction :
    ∃ f : Source.Input → Shape, Computable f ∧ ∀ i,
      (Source.Problem i ↔ Tiles (f i)) ∧ f i ≠ [] ∧
      ∀ x : Cell, (1-x.1,1-x.2) ∈ f i ↔ x ∈ f i := by
  obtain ⟨f,comp,ok⟩ := source_reduction
  exact ⟨_, Numerical.output_comp.comp comp, fun i =>
    ⟨(ok i).trans (Numerical.output_correct _).symm, Numerical.output_shape _⟩⟩

theorem complete_of_source (source : LeanWang.CoREHard Source.Problem) :
    LeanWang.CoREComplete Tiles :=
  Numerical.complete_of_source source_reduction source

theorem undecidable_of_source (source : LeanWang.CoREHard Source.Problem) :
    ¬ ComputablePred Tiles := Circuit.undecidable reduction source

theorem central_of_source (source : LeanWang.CoREHard Source.Problem) :
    ∃ s : Shape, s ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ s ↔ x ∈ s) ∧
      Tiles s ∧ ¬ Periodic.Independent s :=
  Periodic.central_of_circuit reduction source

end QuarterTurns.Mask
