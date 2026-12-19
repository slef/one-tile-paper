import QuarterTurns.PositionEquation

/-! Two seeds sharing a single position square. The untested channel's
clock and private inputs can be read off the target. Its remaining outputs
are absorbed by the free offsets, even if they depend on the tested seed. -/
namespace QuarterTurns.PositionSeed
open Function Position Layers Blocks Lift Orbit

theorem attach {X Y G H U W : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype Y] [Fintype H] [Fintype W] [Nonempty U] [Nonempty W]
    (g : Y → X → G) (f : Y → X → H) (r : H → Y) (u : U → G) (w : W → H)
    (test : ∀ y, Bijective (fun p : X × U => g y p.1 + u p.2))
    (read : ∀ y x t, r (f y x + w t) = y) (inj : Injective w)
    (card : Fintype.card Y * Fintype.card W = Fintype.card H) :
    Exact (Set.range (fun p : Y × X => (g p.1 p.2,f p.1 p.2))) (Prod.map u w) := by
  let a := fun p : Y × X => (g p.1 p.2,f p.1 p.2)
  have unique : Injective (fun p : (Y × X) × U × W => a p.1 + Prod.map u w p.2) := by
    rintro ⟨⟨y,x⟩,i,j⟩ ⟨⟨y',x'⟩,i',j'⟩ he
    obtain ⟨e,h⟩ := Prod.mk.inj he
    have same : y = y' := (read y x j).symm.trans ((congrArg r h).trans (read y' x' j'))
    subst y'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((test y).1 (a₁ := (x,i)) (a₂ := (x',i')) e)
    rw [inj (add_left_cancel h)]
  have ia : Injective a := by
    obtain ⟨t⟩ := (inferInstance : Nonempty (U × W))
    intro x y he
    exact (Prod.mk.inj (unique (a₁ := (x,t)) (a₂ := (y,t)) (by simp [he]))).1
  refine (Graph.range_test ia _).mpr ⟨unique,?_⟩
  rintro ⟨z,h⟩
  choose x eq using fun y => (test y).2 z
  have bij : Bijective (fun p : Y × W => f p.1 (x p.1).1 + w p.2) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_prod,card]⟩
    rintro ⟨i,j⟩ ⟨i',j'⟩ e
    have same : i = i' := (read i _ j).symm.trans ((congrArg r e).trans (read i' _ j'))
    subst i'
    exact Prod.ext rfl (inj (add_left_cancel e))
  obtain ⟨⟨i,j⟩,e⟩ := bij.2 h
  exact ⟨((i,(x i).1),(x i).2,j),Prod.ext (eq i) e⟩

abbrev Aux (q : ℕ) (C D : Type) := (C × D) × (C × D) × Sq (q*q)
abbrev Inputs (q : ℕ) (C D : Type) := (C × D) × Digit q × Digit q

variable {p r q : ℕ} {A B C D V I J K M : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]

def readAux (z : Aux q C D) : Inputs q C D :=
  (z.1,low q z.2.2.1,low q z.2.2.2)

def spare (v : Inputs q C D) : Aux q C D :=
  (0,v.1,high v.2.1,high v.2.2)

def other (R : A → Seed.Layout V C) (src : Digit p ≃ V)
    (Q : Digit q ≃ Slot K M C D) (y : Inputs q C D) (x : Points p r A B) : Aux q C D :=
  let L := R x.1.1
  (y.1,useful L src Q x.2.1 y.2.1 y.2.2,privateSquare L src Q x.2.1 y.2.1 y.2.2 y.1)

omit [AddCommGroup A] [AddCommGroup B] in
theorem read_other [NeZero q] (R : A → Seed.Layout V C) (src : Digit p ≃ V)
    (Q : Digit q ≃ Slot K M C D) (y t : Inputs q C D) (x : Points p r A B) :
    readAux (other R src Q y x + spare t) = y := by
  simp [readAux,other,privateSquare,spare]

theorem spare_inj [NeZero q] : Injective (spare (q := q) (C := C) (D := D)) := by
  rintro ⟨s,x,y⟩ ⟨s',x',y'⟩ e
  simpa [spare,high_injective.eq_iff] using e

variable (L : C → Seed.Layout V A) (R : A → Seed.Layout V C) (src dst : Digit p ≃ V)
    (P : Digit r ≃ Slot I J A B) (Q : Digit q ≃ Slot K M C D)

def pairGraph : Set (Space p r A B × Aux q C D) :=
  Set.range fun z : Inputs q C D × Points p r A B =>
    (data (L z.1.1.1) src dst P z.2,other R src Q z.1 z.2)

variable [NeZero p] [NeZero q] [NeZero r] [Fintype A] [Fintype B] [Fintype C] [Fintype D]

omit [NeZero p] [NeZero r] [Fintype A] [Fintype B] in
theorem extend_test {U : Type} [Nonempty U] (u : U → Space p r A B)
    (test : ∀ c, Bijective (fun t : Points p r A B × U => data (L c) src dst P t.1 + u t.2)) :
    Exact (pairGraph L R src dst P Q) (Prod.map u spare) := by
  refine attach (fun y : Inputs q C D => data (L y.1.1) src dst P) (other R src Q) readAux u spare
    (fun y => test y.1.1) (fun y x t => read_other R src Q y t x) spare_inj ?_
  simp only [Inputs,Aux,Digit,Sq,Fintype.card_prod,ZMod.card]
  ring

theorem left (clock : Blocks.Clock A B) (k : Fin 4) :
    Exact (pairGraph L R src dst P Q) (Prod.map (offsets clock k) spare) :=
  extend_test L R src dst P Q _ (fun c => bijection (L c) src dst P clock k)

theorem basic :
    Exact (pairGraph L R src dst P Q) (Prod.map base spare) := by
  refine extend_test L R src dst P Q base (fun c => ?_)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨base_inj _ _ _ _,?_⟩
  simp only [Points,Basic,Space,Target,Sq,Digit,Fintype.card_prod,ZMod.card]
  ring

def flip (z : Space p r A B × Aux q C D) : Space p q C D × Aux r A B :=
  ((z.2.1,z.1.2.1,z.2.2),(z.1.1,z.1.2.2))

omit [NeZero p] [NeZero q] [NeZero r] [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem mirror (agree : ∀ a c v, (L c).move a v = (R a).move c v)
    (z : Space p r A B × Aux q C D) :
    z ∈ pairGraph L R src dst P Q ↔ flip z ∈ pairGraph R L src dst Q P := by
  constructor
  · rintro ⟨⟨⟨t,i,j⟩,s,v,w,x,y⟩,rfl⟩
    refine ⟨((s,x,y),t,v,w,i,j),?_⟩
    simp only [flip,data,other,agree]
  · rintro ⟨⟨⟨t,i,j⟩,s,v,w,x,y⟩,e⟩
    refine ⟨((s,x,y),t,v,w,i,j),?_⟩
    have eq := congrArg flip e
    change _ = z at eq
    rw [← eq]
    simp only [flip,data,other,agree]

theorem right (agree : ∀ a c v, (L c).move a v = (R a).move c v)
    (clock : Blocks.Clock C D) (k : Fin 4) :
    Exact (pairGraph L R src dst P Q)
      (fun z : Offsets p q C D × Inputs r A B => flip (offsets clock k z.1,spare z.2)) := by
  intro z
  simp_rw [mirror L R src dst P Q agree]
  exact left R L src dst Q P clock k (flip z)

end QuarterTurns.PositionSeed
