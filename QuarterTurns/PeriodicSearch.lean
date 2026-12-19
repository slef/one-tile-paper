import QuarterTurns.PeriodTable
import QuarterTurns.CircuitReduction

/-! A direct proof of the aperiodicity implication. A computable reduction
to one tile need only preserve existence. If every tileable output admitted
two independent periods, finite period tables would enumerate all yes
instances of the source problem. -/
namespace QuarterTurns.Periodic
open Certificate Certificate.PR LeanTrominoes.Computability
open LeanTrominoes.PeriodicSubspaceTiling Numerical

theorem options_pr : Primrec options := by
  have neg : Primrec (fun x : Cell => -x) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) (int_negate_primrec.comp Primrec.snd)
  exact (candidates_primrec neg).comp encode_primrec (Primrec.const 0)

variable {X : Type} [Primcodable X]

theorem member_pr {p : X → Placement} {l : X → List Placement} (hp : Primrec p)
    (hl : Primrec l) : PrimrecPred (fun x => p x ∈ l x) := by
  apply PrimrecPred.of_eq (p := fun x => ∃ a ∈ l x, a = p x)
  · apply PR.ex hl
    exact Primrec.eq.comp Primrec.fst (hp.comp Primrec.snd)
  · intro x; simp

theorem lookup {t : X → Table} {i j : X → ℕ} {p : X → Placement}
    (ht : Primrec t) (hi : Primrec i) (hj : Primrec j) (hp : Primrec p) :
    PrimrecPred (fun x => key (t x).1 (residue (i x) (j x)) (p x) ∈ (t x).2) :=
  member_pr ((fst hp).pair (canon_pr.comp (fst ht)
    (PR.add.comp (residue_pr.comp hi hj) (snd hp)))) (snd ht)

theorem check_pr : PrimrecRel Check := by
  unfold PrimrecRel Check
  apply PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) (fst Primrec.snd))
  apply PR.all (range (fst Primrec.snd))
  apply PR.all (range (fst (snd Primrec.snd)))
  apply PR.ex (options_pr.comp (fst (snd Primrec.snd)))
  apply PrimrecPred.and (lookup (snd (snd (snd Primrec.snd)))
    (fst (snd Primrec.snd)) (fst Primrec.snd) Primrec.fst)
  apply PR.all (options_pr.comp (fst (snd (snd Primrec.snd))))
  exact ((lookup (snd (snd (snd (snd Primrec.snd))))
    (fst (snd (snd Primrec.snd))) (fst (snd Primrec.snd)) Primrec.fst).not.or
    (Primrec.eq.comp Primrec.fst (fst Primrec.snd))).of_eq fun _ => imp_iff_not_or.symm

theorem doubly_re : REPred Doubly := by
  let read (n : ℕ) := (Encodable.decode (α := Table) n).getD default
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  have hc : PrimrecPred (fun x : Shape × ℕ => Check x.1 (read x.2)) :=
    check_pr.comp Primrec.fst (hr.comp Primrec.snd)
  apply (LeanWang.REPred.exists_nat (p := fun s n => Check s (read n)) hc.computablePred).of_eq
  intro s
  rw [check_iff]
  constructor
  · exact fun ⟨_,h⟩ => ⟨_,h⟩
  · rintro ⟨t,h⟩
    exact ⟨Encodable.encode t,by simpa only [read,Encodable.encodek,Option.getD_some] using h⟩

def Independent (s : Shape) :=
  ∃ (P : Set Placement) (u v : Cell), (∀ z, ∃! p, p ∈ P ∧ Covers s p z) ∧
    (∀ k x, (k,x+u) ∈ P ↔ (k,x) ∈ P) ∧
    (∀ k x, (k,x+v) ∈ P ↔ (k,x) ∈ P) ∧ u.1*v.2-u.2*v.1 ≠ 0

theorem independent_iff (s : Shape) : Independent s ↔ Doubly s := by
  constructor
  · rintro ⟨P,u,v,cover,hu,hv,det⟩
    obtain ⟨n,pos,h⟩ := square_period hu hv det
    exact ⟨n,pos,P,h,cover⟩
  · rintro ⟨n,pos,P,h,cover⟩
    refine ⟨P,(n,0),(0,n),cover,?_,?_,by simp [pos.ne']⟩
    · intro k x; simpa using h k x (1,0)
    · intro k x; simpa using h k x (0,1)

theorem obstruction {p : X → Prop} (hard : ¬ ComputablePred p)
    {f : X → Shape} (comp : Computable f) (eq : ∀ x, p x ↔ Tiles (f x)) :
    ∃ x, Tiles (f x) ∧ ¬ Independent (f x) := by
  by_contra! h
  have yes : REPred p := (LeanWang.REPred.comp doubly_re comp).of_eq fun x =>
    ⟨fun d => (eq x).mpr d.tiles,fun hx => (independent_iff _).mp (h x ((eq x).mp hx))⟩
  have no : REPred (fun x => ¬ p x) :=
    (LeanWang.REPred.comp tiles_coRE comp).of_eq (fun x => not_congr (eq x).symm)
  exact hard (ComputablePred.computable_iff_re_compl_re'.mpr ⟨yes,no⟩)

theorem of_undecidable (h : ¬ ComputablePred Tiles) :
    ∃ s, Tiles s ∧ ¬ Independent s :=
  obstruction h Computable.id (fun _ => Iff.rfl)

theorem central_of_circuit (encode : Circuit.Problem ≤₀ Numerical.Problem)
    (source : LeanWang.CoREHard Source.Problem) :
    ∃ s : Shape, s ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ s ↔ x ∈ s) ∧
      Tiles s ∧ ¬ Independent s := by
  have hard : ¬ ComputablePred Numerical.Problem := by
    intro dec
    have r := (Circuit.hard source Tiles tiles_coRE).trans encode
    exact Circuit.undecidable encode source (ComputablePred.computable_of_manyOneReducible r dec)
  obtain ⟨x,yes,no⟩ := obstruction hard output_comp (fun x => (output_correct x).symm)
  exact ⟨_,(output_shape x).1,(output_shape x).2,yes,no⟩

end QuarterTurns.Periodic
