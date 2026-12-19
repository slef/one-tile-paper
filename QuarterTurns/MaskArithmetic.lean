import QuarterTurns.MaskProof

/-! Primitive-recursive verification of the chart, deck and records. -/
namespace QuarterTurns.Mask
open Function Certificate.PR Certificate Layers Lift Numerical Orbit Square Read
open LeanTrominoes.Computability
variable {X : Type} [Primcodable X] {z t a b : X → Cell} {p : X → Data} {d : X → Rectangles.Data}
  {m : X → Code} {e A B : X → Shape} {r : X → Bool} {n : X → ℕ} {u : X → Look} {g : X → Goal}

theorem trans_pr (hn : Primrec n) (ha : Primrec A) (hb : Primrec B) :
    PrimrecPred fun x => transversal (n x) (A x) (B x) := by
  unfold transversal
  apply PrimrecPred.and
  · apply PR.all (grid_pr.comp hn)
    apply PR.ex (ha.comp Primrec.snd)
    apply PR.ex (hb.comp (snd Primrec.snd))
    exact aligned ((cast hn).comp (snd (snd Primrec.snd))) (fst (snd Primrec.snd))
      (PR.sub.comp (fst Primrec.snd) Primrec.fst)
  · apply PR.all ha
    apply PR.all (hb.comp Primrec.snd)
    apply PR.all (ha.comp (snd Primrec.snd))
    apply PR.all (hb.comp (snd (snd Primrec.snd)))
    exact implies (aligned ((cast hn).comp (snd (snd (snd Primrec.snd))))
      (PR.sub.comp (fst (snd (snd Primrec.snd))) (fst (snd Primrec.snd)))
      (PR.sub.comp (fst Primrec.snd) Primrec.fst))
        ((Primrec.eq.comp (fst (snd (snd Primrec.snd))) (fst Primrec.snd)).and
          (Primrec.eq.comp (fst (snd Primrec.snd)) Primrec.fst))

theorem atOrigin_pr (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) (hz : Primrec z) :
    Primrec fun x => atOrigin (n x) (a x) (b x) (z x) :=
  PR.add.comp (PR.sub.comp ha hb) (cell_scale_primrec.comp (cast hn) hz)

theorem cells_pr (hn : Primrec n) (he : Primrec e) (hz : Primrec z) :
    PrimrecPred fun x => z x ∈ cells (n x) (e x) :=
  member (canon_pr.comp hn hz) he

theorem base_pr (hp : Primrec p) : Primrec fun x => baseRow (p x) :=
  fst (clean_pr.comp (fst hp) (snd (snd hp)))

theorem J_pr (hz : Primrec z) : Primrec fun x => J (z x) :=
  (int_negate_primrec.comp (snd hz)).pair (fst hz)

theorem orient_pr (hr : Primrec r) (hz : Primrec z) : Primrec fun x => orient (r x) (z x) :=
  Primrec.ite (Primrec.eq.comp hr (Primrec.const true)) (J_pr hz) hz

theorem same_pr (hp : Primrec p) (he : Primrec e) (hr : Primrec r)
    (ha : Primrec a) (hz : Primrec z) (ht : Primrec t) :
    PrimrecPred fun x => same (p x) (e x) (r x) (a x) (z x) (t x) := by
  have one (w : X → Cell) (hw : Primrec w) :=
    cells_pr ((fst hp).comp Primrec.snd) (he.comp Primrec.snd)
      (orient_pr (hr.comp Primrec.snd)
        (atOrigin_pr ((fst (snd hp)).comp Primrec.snd) (ha.comp Primrec.snd)
          (Primrec.fst (α := Cell)) (hw.comp Primrec.snd)))
  exact PR.all (base_pr hp) (equiv (one _ hz) (one _ ht))

theorem spin_pr {k : X → Fin 4} (hk : Primrec k) (hz : Primrec z) :
    Primrec fun x => spin J (k x) (z x) := by
  have pr := Primrec.ite (Primrec.eq.comp hk (Primrec.const 0)) hz
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1)) (J_pr hz)
      (Primrec.ite (Primrec.eq.comp hk (Primrec.const 2)) (J_pr (J_pr hz))
        (J_pr (J_pr (J_pr hz)))))
  apply pr.of_eq
  intro x
  generalize k x = j
  fin_cases j <;> simp [spin]

theorem passes_pr (hp : Primrec p) (he : Primrec e) :
    PrimrecPred fun x => passes (p x).1 (p x).2.2 (e x) := by
  have ls := clean_pr.comp (fst hp) (snd (snd hp))
  apply PR.all (Primrec.list_cons.comp (fst ls) (snd ls))
  apply PR.all (Primrec.const rotations4)
  apply PR.all ((grid_pr.comp (fst hp)).comp (snd Primrec.snd))
  apply exactly_pr (fst (snd Primrec.snd)) _
    ((Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq (by simp))
  have arg : Primrec (fun z : Cell × Cell × Fin 4 × Shape × X => z.2.2.2.2) :=
    snd (snd (snd Primrec.snd))
  exact cells_pr ((fst hp).comp arg) (he.comp arg)
    (PR.sub.comp (fst Primrec.snd) (spin_pr (fst (snd Primrec.snd)) Primrec.fst))

end QuarterTurns.Mask
