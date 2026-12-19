import QuarterTurns.PositionSeed
import QuarterTurns.Graph

/-! The position test as an exact factorization. The clock input is now
a coordinate of the group. Reindexing by its target value lets the four
batch inverses apply to a single fixed graph. -/
namespace QuarterTurns.PositionSeed
open Function Position Layers Blocks Lift
open Orbit (spin)

abbrev Points (p r : ℕ) (A B : Type) :=
  (A × B) × Digit p × Digit p × Digit r × Digit r
abbrev Offsets (p r : ℕ) (A B : Type) :=
  (A × B) × Digit p × Digit p × Coord r
abbrev Space (p r : ℕ) (A B : Type) := (A × B) × Target p r A B

variable {p r : ℕ} {A B I J V : Type} [AddCommGroup A] [AddCommGroup B]
    (L : Seed.Layout V A) (src dst : Digit p ≃ V)
    (P : Digit r ≃ Slot I J A B) (C : Blocks.Clock A B)

def data (u : Points p r A B) : Space p r A B :=
  let (s,v,w,x,y) := u
  (s,record v w (dst.symm (L.move s.1 (src v))),useful L src P v x y,privateSquare L src P v x y s)

def offsets (k : Fin 4) (u : Offsets p r A B) : Space p r A B :=
  let (d,t,j,z) := u
  (C.ρ d,shift k t j,C.e d,free k z)

def reindex : Points p r A B × Offsets p r A B ≃ (A × B) × Source p r A B where
  toFun := fun ⟨⟨s,v,w,x,y⟩,d,t,j,z⟩ => (s+C.ρ d,v,w,t,j,d,x,y,z)
  invFun := fun ⟨s,v,w,t,j,d,x,y,z⟩ => ((s-C.ρ d,v,w,x,y),d,t,j,z)
  left_inv := by rintro ⟨⟨s,v,w,x,y⟩,d,t,j,z⟩; simp
  right_inv := by rintro ⟨s,v,w,t,j,d,x,y,z⟩; simp

def together (k : Fin 4) (u : (A × B) × Source p r A B) : Space p r A B :=
  (u.1,batch L src dst P C u.1 k u.2)

theorem agree (k : Fin 4) (u : Points p r A B × Offsets p r A B) :
    data L src dst P u.1 + offsets C k u.2 = together L src dst P C k (reindex C u) := by
  rcases u with ⟨⟨s,v,w,x,y⟩,d,t,j,z⟩
  simp [data,offsets,together,reindex,batch,add_comm (C.e d)]

variable [NeZero p] [NeZero r] [Fintype A] [Fintype B]

theorem bijection (k : Fin 4) :
    Bijective (fun u : Points p r A B × Offsets p r A B =>
      data L src dst P u.1 + offsets C k u.2) := by
  have ht : Bijective (together L src dst P C k) := by
    constructor
    · rintro ⟨s,x⟩ ⟨t,y⟩ he
      obtain ⟨rfl,h⟩ := Prod.mk.inj he
      exact Prod.ext rfl ((invert L src dst P C s k).1 h)
    · rintro ⟨s,z⟩
      obtain ⟨x,hx⟩ := (invert L src dst P C s k).2 z
      exact ⟨(s,x),Prod.ext rfl hx⟩
  simp_rw [agree]
  exact ht.comp (reindex C).bijective

theorem equation (k : Fin 4) :
    Exact (Set.range (data L src dst P)) (offsets C k) := by
  have bij := bijection L src dst P C k
  have inj : Injective (data L src dst P) := by
    intro x y he
    exact (Prod.mk.inj (bij.1 (a₁ := (x,0)) (a₂ := (y,0)) (by simp [he]))).1
  exact (Graph.range_test inj _).mpr bij

omit [Fintype A] [Fintype B] [NeZero r] in
theorem offsets_distinct (k : Fin 4) :
    Injective (offsets (p := p) (r := r) C k) := by
  rintro ⟨d,t,j,z⟩ ⟨d',t',j',z'⟩ h
  simp only [offsets,Prod.mk.injEq] at h
  have e := RotatedClock.distinct C (a₁ := d) (a₂ := d') (Prod.ext h.2.2.1 h.1)
  have f := free_inj k h.2.2.2
  have eq : (high t + lift j,lift (-t)) = (high t' + lift j',lift (-t')) := by
    have inj : Injective (rot (m := p*p)) := by
      intro x y he; simpa [rot,Prod.ext_iff,and_comm] using he
    have := h.2.1
    fin_cases k <;> simpa only [shift,spin,Fin.reduceFinMk,inj.eq_iff] using this
  have tj := Window.digits.1 (a₁ := (t,j)) (a₂ := (t',j')) (Prod.mk.inj eq).1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj tj
  rw [e,f]

abbrev Basic (p r : ℕ) (A B : Type) := (A × B) × Digit p × Digit p × Digit r × Digit r

def base (u : Basic p r A B) : Space p r A B :=
  let (e,i,j,a,b) := u
  (0,(lift i,lift j),e,(high a,high b))

omit [Fintype A] [Fintype B] in
theorem base_inj : Injective (fun u : Points p r A B × Basic p r A B =>
    data L src dst P u.1 + base u.2) := by
  rintro ⟨⟨s,v,w,x,y⟩,e,i,j,a,b⟩ ⟨⟨s',v',w',x',y'⟩,e',i',j',a',b'⟩ h
  simp only [data,base,record,privateSquare,Prod.mk_add_mk,Prod.mk.injEq,add_zero] at h
  obtain ⟨rfl,⟨hu,hw⟩,hc,hx,hy⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Window.digits.1 (a₁ := (v,i)) (a₂ := (v',i')) hu)
  have ex := congrArg (low r) hx
  have ey := congrArg (low r) hy
  simp only [map_add,low_high,low_lift,zero_add,add_zero] at ex ey
  subst x' y'
  have ej := congrArg (low p) hw
  simp only [map_add,low_high,low_lift,zero_add,add_right_inj] at ej
  subst j'
  have ew := high_injective (add_right_cancel (add_right_cancel hw))
  have ea := high_injective (add_left_cancel hx)
  have eb := high_injective (add_left_cancel hy)
  rw [ew,ea,eb,add_left_cancel hc]

theorem basic_equation :
    Exact (Set.range (data L src dst P)) (base (p := p) (r := r)) := by
  have inj := base_inj L src dst P
  have unique : Injective (data L src dst P) := by
    intro x y he
    exact (Prod.mk.inj (inj (a₁ := (x,0)) (a₂ := (y,0)) (by simp [he]))).1
  apply (Graph.range_test unique _).mpr
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,?_⟩
  simp only [Points,Basic,Space,Target,Sq,Digit,Fintype.card_prod,ZMod.card]
  ring


section Physical
open RotatedClock
variable {a b : ℕ} [Fact a.Prime] [Fact b.Prime]
    (M : Clock.Multiplier (ZMod a)) (N : Clock.Multiplier (ZMod b))
    (D : Eigen.Data a) (E : Eigen.Data b)

noncomputable def turnSpace (u : Space p r (ZMod a) (ZMod b)) : Space p r (ZMod a) (ZMod b) :=
  let (s,w,c,z) := u
  let x := D.single.turn (s.1,c.1)
  let y := E.single.turn (s.2,c.2)
  ((x.1,y.1),rot w,(x.2,y.2),rot z)

omit [NeZero p] [NeZero r] in
theorem physical (k : Fin 4) (u : Offsets p r (ZMod a) (ZMod b)) :
    spin (turnSpace D E) k (offsets (Clock.offsets M N false) 0 u) =
      offsets (clock M N D E k) k u := by
  rcases u with ⟨d,t,j,z⟩
  let join := fun (c : Sq a × Sq b) =>
    ((c.1.1,c.2.1),shift k t j,(c.1.2,c.2.2),free k z)
  refine Eq.trans ?_ (congrArg join (rotated M N D E k d))
  fin_cases k <;> rfl

theorem all_turns (R : Seed.Layout V (ZMod a))
    (P : Digit r ≃ Slot I J (ZMod a) (ZMod b)) (k : Fin 4) :
    Exact (Set.range (data R src dst P))
      (fun u => spin (turnSpace D E) k (offsets (Clock.offsets M N false) 0 u)) := by
  simp_rw [physical]
  exact equation R src dst P (clock M N D E k) k

end Physical

end QuarterTurns.PositionSeed
