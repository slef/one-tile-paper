import QuarterTurns.MaskArithmetic

/-! The certificate verifier is primitive recursive. -/
namespace QuarterTurns.Mask
open Function Certificate.PR Certificate Layers Lift Numerical Orbit Square Read
open LeanTrominoes.Computability
variable {X : Type} [Primcodable X] {z t a b : X → Cell} {p : X → Data} {d : X → Rectangles.Data}
  {m : X → Code} {e A B : X → Shape} {r : X → Bool} {n : X → ℕ} {u : X → Look} {g : X → Goal}

theorem goals_pr : Primrec goals :=
  Primrec.list_cons.comp (Primrec.const (false,[]))
    (Primrec.list_map Primrec.snd ((Primrec.const true).pair Primrec.snd))

theorem source_pr (hd : Primrec d) (hg : Primrec g) (hz : Primrec z) (ht : Primrec t) :
    PrimrecPred fun x => source (d x) (g x) (z x) (t x) :=
  branch (Primrec.eq.comp (fst hg) (Primrec.const true))
    (row_pr (fst hd) (snd hg) hz ht) (common_pr hd hz ht)

theorem move_pr (hu : Primrec u) (hz : Primrec z) :
    Primrec fun x => (move (u x)).cell (z x) := by
  have line {c : X → Bool} {v i : X → ℤ} (hc : Primrec c) (hv : Primrec v) (hi : Primrec i) :
      Primrec (fun x => Move.line (c x) (i x) (v x)) :=
    let y := int_subtract_primrec.comp hv hi
    Primrec.ite (Primrec.eq.comp hc (Primrec.const true)) (int_negate_primrec.comp y) y
  have f := snd (snd hu)
  exact (line (fst f) (fst hz) (fst (snd (snd f)))).pair
    (line (fst (snd f)) (snd hz) (snd (snd (snd f))))

theorem bound_pr (hp : Primrec p) (hd : Primrec d) (hm : Primrec m) :
    Primrec fun x => bound (p x) (d x) (m x) := by
  have bump {j : X → ℕ} (hj : Primrec j) :=
    Primrec.nat_add.comp hj (Primrec.ite (Primrec.eq.comp hj (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 0))
  have c := snd (snd (snd hm))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (fst hp) (fst hd)) (bump (fst c))) (bump (fst (snd (snd c))))

theorem supplies_pr (hd : Primrec d) (hp : Primrec p) (he : Primrec e)
    (ha : Primrec a) (hm : Primrec m) :
    PrimrecPred fun x => supplies (d x) (p x) (e x) (a x) (m x) := by
  have b := grid_pr.comp (bound_pr hp hd hm)
  apply (valid_pr hd hm).and
  apply PR.all b
  apply PR.all (b.comp Primrec.snd)
  have f : Primrec (fun z : Cell × Cell × X => z.2.2) := snd Primrec.snd
  exact implies (rel_pr (hd.comp f) (hm.comp f) (fst Primrec.snd) Primrec.fst)
    (same_pr (hp.comp f) (he.comp f) (Primrec.const false) (ha.comp f)
      (fst Primrec.snd) Primrec.fst)

theorem reveals_pr (hd : Primrec d) (hp : Primrec p) (ha : Primrec A) (he : Primrec e)
    (hg : Primrec g) (hu : Primrec u) :
    PrimrecPred fun x => reveals (d x) (p x) (A x) (e x) (g x) (u x) := by
  have b := grid_pr.comp (Primrec.nat_mul.comp (fst hp) (fst hd))
  apply (member (fst (snd hu)) ha).and
  apply PR.all b
  apply PR.all (b.comp Primrec.snd)
  have f : Primrec (fun z : Cell × Cell × X => z.2.2) := snd Primrec.snd
  have view := hu.comp f
  exact implies (same_pr (hp.comp f) (he.comp f) (fst view) (fst (snd view))
    (move_pr view (fst Primrec.snd)) (move_pr view Primrec.fst))
    (source_pr (hd.comp f) (hg.comp f) (fst Primrec.snd) Primrec.fst)

theorem check_pr : PrimrecRel Check := by
  have hd : Primrec (fun x : Rectangles.Data × Proof => x.1) := Primrec.fst
  have hw : Primrec (fun x : Rectangles.Data × Proof => x.2) := Primrec.snd
  have hp := fst hw
  have ha := fst (snd hw)
  have hm := fst (snd (snd hw))
  have hv := fst (snd (snd (snd hw)))
  have hb := snd (snd (snd (snd hw)))
  have ls := subsets_pr.comp (grid_pr.comp (fst hp))
  unfold PrimrecRel Check
  apply (legal_pr.comp hp).and
  apply (trans_pr (fst (snd hp)) ha (base_pr hp)).and
  apply PrimrecPred.and
  · apply PR.ex ls
    apply (passes_pr (hp.comp Primrec.snd) Primrec.fst).and
    apply PR.all (ha.comp Primrec.snd)
    apply PR.ex (hm.comp (snd Primrec.snd))
    exact supplies_pr (hd.comp (snd (snd Primrec.snd))) (hp.comp (snd (snd Primrec.snd)))
      (fst (snd Primrec.snd)) (fst Primrec.snd) Primrec.fst
  · apply PR.all ls
    apply implies (passes_pr (hp.comp Primrec.snd) Primrec.fst)
    apply PrimrecPred.or
    · apply PR.ex (hb.comp Primrec.snd)
      apply PrimrecPred.not
      apply Patch.fits_pr ((cast (fst (snd hp))).comp (snd Primrec.snd)) Primrec.fst
      exact cells_pr ((fst hp).comp (snd (snd Primrec.snd))) (fst (snd Primrec.snd)) Primrec.fst
    · apply PR.all ((goals_pr.comp hd).comp Primrec.snd)
      apply PR.ex (hv.comp (snd Primrec.snd))
      exact reveals_pr (hd.comp (snd (snd Primrec.snd))) (hp.comp (snd (snd Primrec.snd)))
        (ha.comp (snd (snd Primrec.snd))) (fst (snd Primrec.snd)) (fst Primrec.snd) Primrec.fst

end QuarterTurns.Mask
