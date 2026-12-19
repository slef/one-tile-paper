import QuarterTurns.Certificate

/-! Total search for an encoded certificate. The search strategy comes
from TranslationTiling/Proofs/ComputableSearch.lean in the 3D project.
Here Mathlib's Computable.find supplies minimization directly. -/
namespace QuarterTurns.Certificate
open LeanTrominoes.Computability Square

namespace PR
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

theorem all {l : X → List Y} {p : X → Y → Prop}
    (hl : Primrec l) (hp : PrimrecPred (fun z : Y × X => p z.2 z.1)) :
    PrimrecPred (fun x => ∀ y ∈ l x, p x y) :=
  (show PrimrecRel (fun y x => p x y) from hp).forall_mem_list.comp hl Primrec.id

theorem ex {l : X → List Y} {p : X → Y → Prop}
    (hl : Primrec l) (hp : PrimrecPred (fun z : Y × X => p z.2 z.1)) :
    PrimrecPred (fun x => ∃ y ∈ l x, p x y) :=
  (show PrimrecRel (fun y x => p x y) from hp).exists_mem_list.comp hl Primrec.id

theorem fst {f : X → Y × Z} (h : Primrec f) : Primrec (fun x => (f x).1) := Primrec.fst.comp h
theorem snd {f : X → Y × Z} (h : Primrec f) : Primrec (fun x => (f x).2) := Primrec.snd.comp h

theorem cast {f : X → ℕ} (h : Primrec f) : Primrec (fun x => (f x : ℤ)) :=
  int_ofNat_primrec.comp h

theorem range {f : X → ℕ} (h : Primrec f) : Primrec (fun x => List.range (f x)) :=
  Primrec.list_range.comp h

theorem turn_pr : Primrec turn :=
  Primrec.list_map Primrec.id
    ((int_negate_primrec.comp (snd Primrec.snd)).pair (fst Primrec.snd))

theorem rows_pr : Primrec rows := by
  have rot : Primrec rotations :=
    Primrec.list_cons.comp Primrec.id (Primrec.list_cons.comp turn_pr
      (Primrec.list_cons.comp (turn_pr.comp turn_pr)
        (Primrec.list_cons.comp (turn_pr.comp (turn_pr.comp turn_pr)) (Primrec.const []))))
  exact Primrec.list_flatMap (Primrec.list_cons.comp Primrec.fst Primrec.snd) (rot.comp Primrec.snd)

theorem aligned {m : X → ℤ} {u v : X → Cell} (hm : Primrec m) (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred fun x => Aligned (m x) (u x) (v x) := by
  have div (a b : X → ℤ) (ha : Primrec a) (hb : Primrec b) :=
    int_divides_primrec.comp hm (int_subtract_primrec.comp ha hb)
  refine ((div _ _ (fst hu) (fst hv)).and (div _ _ (snd hu) (snd hv))).of_eq ?_
  intro x
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),by simp [Prod.ext_iff]; omega⟩
  · rintro ⟨w,he⟩
    rw [he]
    exact ⟨⟨w.1,by simp⟩,⟨w.2,by simp⟩⟩

theorem residue_pr : Primrec₂ residue := (cast Primrec.fst).pair (cast Primrec.snd)
theorem delta_pr {m i j : X → ℕ} (hm : Primrec m) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => delta (m x) (i x) (j x)) :=
  (int_subtract_primrec.comp (cast hi) (cast hm)).pair
    (int_subtract_primrec.comp (cast hj) (cast hm))

theorem D_pr : Primrec D :=
  (int_subtract_primrec.comp (Primrec.const 1) Primrec.snd).pair Primrec.fst

theorem rowlist {d : X → Deck} (hd : Primrec d) : Primrec (fun x => rows (d x)) :=
  rows_pr.comp hd
theorem spun {s : X → Shape} (hs : Primrec s) : Primrec (fun x => turn (s x)) :=
  turn_pr.comp hs
theorem rot {s : X → Cell} (hs : Primrec s) : Primrec (fun x => D (s x)) := D_pr.comp hs
theorem add : Primrec₂ (fun x y : Cell => x+y) := cell_add_primrec

set_option maxHeartbeats 1500000 in
theorem check : PrimrecRel Good := by
  unfold PrimrecRel Good
  refine PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 1) (fst Primrec.snd)) ?_
  refine PrimrecPred.and ?_ (PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_))
  · apply PR.all (range (fst Primrec.snd))
    apply PR.all (range (fst (snd Primrec.snd)))
    apply PR.ex (snd (snd (snd Primrec.snd)))
    exact aligned (cast (fst (snd (snd (snd Primrec.snd)))))
      (residue_pr.comp (fst (snd Primrec.snd)) (fst Primrec.snd)) (fst Primrec.fst)
  · apply PR.all (snd Primrec.snd)
    apply PR.all (snd (snd Primrec.snd))
    exact (aligned (cast (fst (snd (snd Primrec.snd)))) (fst (fst Primrec.snd))
      (fst Primrec.fst)).not.or (Primrec.eq.comp (fst Primrec.snd) Primrec.fst)
  · apply PR.all (snd Primrec.snd)
    refine PrimrecPred.and ?_ ?_
    · apply PR.ex (rowlist (fst Primrec.snd))
      exact Primrec.eq.comp (snd (fst Primrec.snd)) Primrec.fst
    · apply PR.ex (snd (snd Primrec.snd))
      exact (Primrec.eq.comp (fst Primrec.fst) (rot (fst (fst Primrec.snd)))).and
        (Primrec.eq.comp (snd Primrec.fst) (spun (snd (fst Primrec.snd))))
  · apply PR.all (rowlist Primrec.fst)
    apply PR.all (range (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (fst (snd Primrec.snd))) (Primrec.const 1)))
    apply PR.all (range (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (fst (snd (snd Primrec.snd)))) (Primrec.const 1)))
    refine PrimrecPred.or (aligned (cast (fst (snd (snd (snd Primrec.snd)))))
      (delta_pr (fst (snd (snd (snd Primrec.snd)))) (fst Primrec.snd) Primrec.fst)
      (Primrec.const 0)) ?_
    apply PR.ex (snd (snd (snd (snd Primrec.snd))))
    apply PR.ex (snd (snd (snd (snd (snd Primrec.snd)))))
    refine PrimrecPred.and (Primrec.eq.comp (snd (fst Primrec.snd))
      (fst (snd (snd (snd Primrec.snd))))) ?_
    refine PrimrecPred.and (Primrec.eq.comp (snd Primrec.fst)
      (fst (snd (snd (snd Primrec.snd))))) ?_
    exact Primrec.eq.comp (add.comp (delta_pr (fst (snd (snd (snd (snd (snd Primrec.snd))))))
      (fst (snd (snd Primrec.snd))) (fst (snd Primrec.snd))) (fst (fst Primrec.snd)))
      (fst Primrec.fst)

end PR

variable {X Y : Type} [Primcodable X] [Primcodable Y] [Inhabited Y]

/-- Search over all codes, treating malformed codes as the default. -/
theorem total_search {R : X → Y → Prop} (test : PrimrecRel R) (total : ∀ x, ∃ y, R x y) :
    ∃ f : X → Y, Computable f ∧ ∀ x, R x (f x) := by
  classical
  let read := fun n => (Encodable.decode (α := Y) n).getD default
  have pr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  let P := fun x n => R x (read n)
  have ex (x : X) : ∃ n, P x n := by
    obtain ⟨y,hy⟩ := total x
    exact ⟨Encodable.encode y,by simpa [P,read,Encodable.encodek] using hy⟩
  have comp : ComputablePred (fun p : X × ℕ => P p.1 p.2) :=
    (test.comp Primrec.fst (pr.comp Primrec.snd)).computablePred
  exact ⟨_,pr.to_comp.comp (Computable.find (P := P) comp ex),fun x => Nat.find_spec (ex x)⟩

theorem search : ∃ f : Deck → Code, Computable f ∧ ∀ d, Good d (f d) :=
  total_search PR.check exists_good

end QuarterTurns.Certificate
