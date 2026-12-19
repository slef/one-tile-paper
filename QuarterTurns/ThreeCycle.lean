import QuarterTurns.Guard

/-! A cyclic exclusion for a frame, a selected ordinary symbol,
and a seed. All three directions rotate together. -/
namespace QuarterTurns.Guard.Three
open Function Channel Lift QuarterTurns.Frame
variable {A B C K L M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Fintype A] [Fintype B] [Fintype C]

def cycle (a : K → A) (b : L → B) (c : M → C)
    (f : C → K) (g : A → L) (h : B → M) (p : A × B × C) :=
  (p.1 + a (f p.2.2),p.2.1 + b (g p.1),p.2.2 + c (h p.2.1))

theorem exclude (a : K → A) (b : L → B) (c : M → C) :
    (∀ f g h, Bijective (cycle a b c f g h)) ↔ ¬ (Active a ∧ Active b ∧ Active c) := by
  classical
  constructor
  · rintro pass ⟨⟨k,k',na⟩,⟨l,l',nb⟩,⟨m,m',nc⟩⟩
    let x := a k - a k'
    let y := b l - b l'
    let z := c m - c m'
    have nx : x ≠ 0 := sub_ne_zero.mpr na
    have ny : y ≠ 0 := sub_ne_zero.mpr nb
    have nz : z ≠ 0 := sub_ne_zero.mpr nc
    have inj := (pass (fun u => if u = 0 then k else k')
      (fun u => if u = 0 then l else l') (fun u => if u = 0 then m else m')).1
    have eq : (x,y,z) = (0 : A × B × C) := inj (by simp [cycle,nx,ny,nz]; simp [x,y,z])
    exact nx (congrArg Prod.fst eq)
  · intro no f g h
    apply Injective.bijective_of_finite
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ he
    change (x+a (f z),y+b (g x),z+c (h y)) = (u+a (f w),v+b (g u),w+c (h v)) at he
    obtain ⟨ea,eb,ec⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have first (e : x = u) : (x,y,z) = (u,v,w) := by
      subst u
      have := add_right_cancel eb
      subst v
      rw [add_right_cancel ec]
    have last (e : z = w) : x = u := by subst w; exact add_right_cancel ea
    have mid (e : y = v) : z = w := by subst v; exact add_right_cancel ec
    by_cases eq : x = u
    · exact first eq
    have nw := mt last eq
    have nv := mt mid nw
    apply False.elim
    apply no
    exact ⟨⟨f z,f w,fun e => eq (add_right_cancel (ea.trans (congrArg (u+·) e.symm)))⟩,
      ⟨g x,g u,fun e => nv (add_right_cancel (eb.trans (congrArg (v+·) e.symm)))⟩,
      ⟨h y,h v,fun e => nw (add_right_cancel (ec.trans (congrArg (w+·) e.symm)))⟩⟩

variable {G P I : Type} [AddCommGroup G] [AddCommGroup P] {w : I → G}
    {σ : G ≃+ G} {τ : P ≃+ P} {E : Set (G × P)}
    (a : View τ A) (b : View τ B) (c : View τ C)
    (r : Lines σ K) (u : Lines σ L) (v : Lines σ M)

def read := a.read.prod (joint b c)
def offset (o : Bool) (x : K) (y : L) (z : M) :=
  r.dir o x + u.dir o y + v.dir o z

abbrev Id (A B C K L M : Type) := Bool × (C → K) × (A → L) × (B → M)
def shifts (p : Id A B C K L M) (q : P) :=
  offset r u v p.1 (p.2.1 (c.read q)) (p.2.2.1 (a.read q)) (p.2.2.2 (b.read q))

omit [Fintype A] [Fintype B] [Fintype C] in
theorem closed : ShiftFamily.Closed σ τ (shifts a b c r u v) := by
  rintro ⟨o,f,g,h⟩
  refine ⟨(!o,r.next o ∘ f ∘ c.turn.symm,u.next o ∘ g ∘ a.turn.symm,
    v.next o ∘ h ∘ b.turn.symm),fun p => ?_⟩
  simp [shifts,offset,r.turn,u.turn,v.turn,a.commute,b.commute,c.commute]

theorem local_iff [Fintype I] [Fintype P]
    (base : Exact E (offsets w 0)) (inj : Injective w) (stable : ShiftFamily.Stable w σ)
    (onto : Surjective (read a b c))
    (X : Bool → G → K → A) (Y : Bool → G → L → B) (Z : Bool → G → M → C)
    (loc : ∀ o t k l m, read a b c (output base (t-offset r u v o k l m)) =
      (X o t k,Y o t l,Z o t m)) :
    ShiftFamily.Pass w σ τ (shifts a b c r u v) E ↔
      ∀ o t, ¬ (Active (X o t) ∧ Active (Y o t) ∧ Active (Z o t)) := by
  rw [ShiftFamily.iff_plain _ _ _ _ inj stable (closed a b c r u v)]
  have eq (o : Bool) (f : C → K) (g : A → L) (h : B → M) :
      Exact E (offsets w (shifts a b c r u v (o,f,g,h))) ↔
        ∀ t, Bijective (cycle (X o t) (Y o t) (Z o t) f g h) := by
    let m := fun e : A × B × C => offset r u v o (f e.2.2) (g e.1) (h e.2.1)
    rw [show shifts a b c r u v (o,f,g,h) = m ∘ read a b c from rfl,
      ShiftFamily.project base _ onto,Channel.equation (direct_exact _)]
    simp only [direct_read,comp_apply,m,loc]
    rfl
  simp only [Prod.forall,eq,← exclude]
  exact ⟨fun h o t f g j => h o f g j t,fun h o f g j t => h o t f g j⟩

end QuarterTurns.Guard.Three
