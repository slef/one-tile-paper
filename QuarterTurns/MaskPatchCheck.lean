import QuarterTurns.MaskPatch

/-! Finite tests for the exact multiplicity of a point in a bar
patch. The same test applies to the rows of a quotient deck. -/
namespace QuarterTurns.Certificate.PR
open LeanTrominoes.Computability
variable {X Y : Type} [Primcodable X] [Primcodable Y]

theorem sub : Primrec₂ (fun x y : Cell => x-y) :=
  (int_subtract_primrec.comp (fst Primrec.fst) (fst Primrec.snd)).pair
    (int_subtract_primrec.comp (snd Primrec.fst) (snd Primrec.snd))

def Exactly (l : List Y) (f : Y → Prop) (q : Prop) :=
  ((∃ i ∈ l, f i) ↔ q) ∧ ∀ i ∈ l, ∀ j ∈ l, f i → f j → i = j

theorem exactly_pr {l : X → List Y} {f : X → Y → Prop} {q : X → Prop}
    (hl : Primrec l) (hf : PrimrecPred (fun z : Y × X => f z.2 z.1))
    (hq : PrimrecPred q) :
    PrimrecPred fun x => Exactly (l x) (f x) (q x) := by
  refine (equiv (ex hl hf) hq).and ?_
  apply all hl
  apply all (hl.comp Primrec.snd)
  exact implies (hf.comp Primrec.snd)
    (implies (hf.comp (Primrec.fst.pair (snd Primrec.snd)))
      (Primrec.eq.comp (fst Primrec.snd) Primrec.fst))

omit [Primcodable Y] in
theorem exactly_iff [DecidableEq Y] (l : List Y) (f : Y → Prop) :
    Exactly l f True ↔ ∃! i : ↥l.toFinset, f i.val := by
  classical
  constructor
  · rintro ⟨eq,h⟩
    obtain ⟨i,hi,yes⟩ := eq.mpr trivial
    exact ⟨⟨i,List.mem_toFinset.mpr hi⟩,yes,fun j hj => Subtype.ext
      (h _ (List.mem_toFinset.mp j.property) i hi hj yes)⟩
  · intro h
    obtain ⟨i,hi⟩ := h.exists
    exact ⟨iff_true_intro ⟨i.val,List.mem_toFinset.mp i.property,hi⟩,
      fun a ha b hb fa fb => congrArg Subtype.val
        (h.unique (y₁ := ⟨a,List.mem_toFinset.mpr ha⟩)
          (y₂ := ⟨b,List.mem_toFinset.mpr hb⟩) fa fb)⟩

end QuarterTurns.Certificate.PR

namespace QuarterTurns.Mask.Patch
open LeanTrominoes.Computability Certificate.PR Certificate Lift
variable {X : Type} [Primcodable X] {z : X → Cell} {d : X → ℤ}
    {j : X → Pick} {l : X → Shape} {A : X → List Center}

theorem at_pr (hd : Primrec d) (hz : Primrec z) (hj : Primrec j) :
    Primrec fun x => atCell (d x) (z x) (j x) := by
  have b := fst hj
  have a := int_multiply_primrec.comp ((Primrec.dom_finite
    (fun p : Pick => ((p.2.val : ℤ)-1))).comp hj) hd
  have offset := Primrec.ite (Primrec.eq.comp b (Primrec.const true))
    ((Primrec.const (0 : ℤ)).pair a) (a.pair (Primrec.const 0))
  exact (b.pair (PR.sub.comp hz offset)).of_eq (fun x => by simp [atCell,barPoint])

theorem pool_pr (hd : Primrec d) (hl : Primrec l) :
    Primrec fun x => pool (d x) (l x) := by
  apply Primrec.list_flatMap hl
  apply Primrec.list_map (Primrec.const options)
  exact at_pr (hd.comp (fst Primrec.fst)) (snd Primrec.fst) Primrec.snd

theorem fits_pr {E : X → Set Cell} (hd : Primrec d) (hl : Primrec l)
    (he : PrimrecPred (fun z : Cell × X => z.1 ∈ E z.2)) :
    PrimrecPred fun x => Fits (d x) (E x) (l x) := by
  apply PR.ex (subsets_pr.comp (pool_pr hd hl))
  apply PR.all (hl.comp Primrec.snd)
  let f := fun (x : Cell × List Center × X) (j : Pick) => atCell (d x.2.2) x.1 j ∈ x.2.1
  have hf : PrimrecPred (fun z : Pick × Cell × List Center × X => f z.2 z.1) :=
    member (at_pr (hd.comp (snd (snd Primrec.snd))) (fst Primrec.snd) Primrec.fst)
      (fst (snd Primrec.snd))
  apply (exactly_pr (f := f) (Primrec.const options) hf
    (he.comp (Primrec.fst.pair (snd Primrec.snd)))).of_eq
  intro x
  simp only [Exactly,mem,true_and,forall_const,Local,f]

end QuarterTurns.Mask.Patch
