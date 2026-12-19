import QuarterTurns.Mask

/-! Primitive-recursive tests for mask validity and agreement. -/
namespace QuarterTurns.Certificate.PR
open LeanTrominoes.Computability
variable {X Y : Type} [Primcodable X] [Primcodable Y] {p q r : X → Prop}

theorem implies (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x → q x :=
  (hp.not.or hq).of_eq (fun _ => or_iff_not_imp_left.trans (by simp))

theorem equiv (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x ↔ q x :=
  ((implies hp hq).and (implies hq hp)).of_eq (fun _ => iff_iff_implies_and_implies.symm)

theorem branch [DecidablePred p] (hp : PrimrecPred p) (hq : PrimrecPred q)
    (hr : PrimrecPred r) : PrimrecPred fun x => if p x then q x else r x :=
  ((hp.and hq).or (hp.not.and hr)).of_eq (fun x => by by_cases h : p x <;> simp [h])

theorem member {a : X → Y} {u : X → List Y} (ha : Primrec a) (hu : Primrec u) :
    PrimrecPred fun x => a x ∈ u x :=
  (ex (p := fun x y => y = a x) hu (Primrec.eq.comp Primrec.fst (ha.comp Primrec.snd))).of_eq
    (by simp)

theorem modEq {a b : X → ℤ} {m : X → ℕ} (hm : Primrec m) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => a x ≡ b x [ZMOD m x] :=
  (int_divides_primrec.comp (cast hm) (int_subtract_primrec.comp hb ha)).of_eq
    (fun _ => Int.modEq_iff_dvd.symm)
end QuarterTurns.Certificate.PR

namespace QuarterTurns.Mask
open LeanTrominoes.Computability Certificate.PR Certificate
variable {X : Type} [Primcodable X] {z t : X → Cell} {d : X → Rectangles.Data}
  {m : X → Code} {s : X → Shape} {c : X → Centers} {a : X → ℤ}

theorem valid_pr (hd : Primrec d) (hm : Primrec m) :
    PrimrecPred fun x => valid (d x) (m x) := by
  have yes : PrimrecPred (fun _ : X => True) :=
    (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq (by simp)
  have k := fst hm
  have u := snd (snd (snd hm))
  exact branch (Primrec.eq.comp k (Primrec.const 0)) yes
    (branch (Primrec.eq.comp k (Primrec.const 1)) (member (fst (snd hm)) (snd hd))
      (branch (Primrec.eq.comp k (Primrec.const 2)) yes
        ((Primrec.nat_le.comp (Primrec.const 3) (fst u)).and
          (Primrec.nat_lt.comp (Primrec.const 0) (fst (snd (snd u)))))))

theorem center_pr (hc : Primrec c) (ha : Primrec a) :
    PrimrecPred fun x => center (c x) (a x) :=
  (modEq (fst hc) ha (fst (snd hc))).and
    (modEq (fst (snd (snd hc))) ha (snd (snd (snd hc))))

theorem selected_pr (hc : Primrec c) (ha : Primrec a) :
    PrimrecPred fun x => selected (c x) (a x) :=
  (center_pr hc (int_add_primrec.comp ha (Primrec.const 1))).or
    ((center_pr hc ha).or (center_pr hc (int_subtract_primrec.comp ha (Primrec.const 1))))

theorem stripe_pr (hc : Primrec c) (hz : Primrec z) (ht : Primrec t) :
    PrimrecPred fun x => stripe (c x) (z x) (t x) :=
  let p := selected_pr hc (fst hz)
  (equiv p (selected_pr hc (fst ht))).and
    ((implies p (Primrec.eq.comp (snd hz) (snd ht))).and
      (implies p.not (Primrec.eq.comp (fst hz) (fst ht))))

theorem flip_pr {b : X → Bool} (hb : Primrec b) (hz : Primrec z) :
    Primrec fun x => flip (b x) (z x) :=
  Primrec.ite (Primrec.eq.comp hb (Primrec.const true)) ((snd hz).pair (fst hz)) hz

theorem row_pr {n : X → ℕ} (hn : Primrec n) (hs : Primrec s) (hz : Primrec z) (ht : Primrec t) :
    PrimrecPred fun x => row (n x) (s x) (z x) (t x) := by
  have coord (f : Cell → ℤ) (hf : Primrec f) (w : X → Cell) (hw : Primrec w) :
      PrimrecPred (fun x => ∃ a ∈ s x, f (w x) ≡ f a [ZMOD n x]) :=
    PR.ex hs (modEq (hn.comp Primrec.snd) ((hf.comp hw).comp Primrec.snd) (hf.comp Primrec.fst))
  refine ((equiv (coord _ Primrec.fst _ hz) (coord _ Primrec.fst _ ht)).and
    (equiv (coord _ Primrec.snd _ hz) (coord _ Primrec.snd _ ht))).of_eq ?_
  intro x
  simp [row,BarVertex.pair,Grid.column,Grid.row,ZMod.intCast_eq_intCast_iff]

theorem common_pr (hd : Primrec d) (hz : Primrec z) (ht : Primrec t) :
    PrimrecPred fun x => common (d x) (z x) (t x) := by
  have bit (w : X → Cell) (hw : Primrec w) :=
    Rectangles.bit_pr.comp (((fst hd).comp (Primrec.snd (α := Shape))).pair
      (Primrec.fst.pair (hw.comp Primrec.snd)))
  refine (PR.all (p := fun x s => Rectangles.bit (d x).1 s (z x) ↔ Rectangles.bit (d x).1 s (t x))
    (snd hd) (equiv (bit _ hz) (bit _ ht))).of_eq ?_
  intro x
  simp [common,funext_iff,Rectangles.word]

theorem rel_pr (hd : Primrec d) (hm : Primrec m) (hz : Primrec z) (ht : Primrec t) :
    PrimrecPred fun x => rel (d x) (m x) (z x) (t x) := by
  have k := fst hm
  have b := fst (snd (snd hm))
  have u := flip_pr b hz
  have v := flip_pr b ht
  exact branch (Primrec.eq.comp k (Primrec.const 0)) (common_pr hd hz ht)
    (branch (Primrec.eq.comp k (Primrec.const 1)) (row_pr (fst hd) (fst (snd hm)) hz ht)
      (branch (Primrec.eq.comp k (Primrec.const 2)) (Primrec.eq.comp (fst u) (fst v))
        (stripe_pr (snd (snd (snd hm))) u v)))

end QuarterTurns.Mask
