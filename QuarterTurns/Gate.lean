import QuarterTurns.ShiftFamily

/-! A two-channel exclusion, with independent (possibly non-additive)
parametrizations of the two directions. -/
namespace QuarterTurns.Gate
open Function Channel Lift QuarterTurns.Frame
variable {A B K L : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B]

def mapPair (c : K → A) (d : L → B) (f : B → K) (g : A → L) (p : A × B) :=
  (p.1 + c (f p.2),p.2 + d (g p.1))

theorem pair (c : K → A) (d : L → B) :
    (∀ f g, Bijective (mapPair c d f g)) ↔ ¬(Active c ∧ Active d) := by
  classical
  constructor
  · rintro pass ⟨⟨k,l,ne⟩,⟨x,y,nd⟩⟩
    let a := c k - c l
    let b := d x - d y
    have ha : a ≠ 0 := sub_ne_zero.mpr ne
    have hb : b ≠ 0 := sub_ne_zero.mpr nd
    have h := (pass (fun u => if u = 0 then k else l)
      (fun v => if v = 0 then x else y)).1 (a₁ := (a,b)) (a₂ := 0)
    apply ha
    exact congrArg Prod.fst (h (by simp [mapPair,ha,hb]; simp [a,b]))
  · intro no f g
    apply Injective.bijective_of_finite
    rintro ⟨a,b⟩ ⟨x,y⟩ h
    obtain ⟨hc,hd⟩ := Prod.mk.inj h
    by_cases eq : a = x
    · subst x
      exact Prod.ext rfl (add_right_cancel hd)
    · have diff : b ≠ y := by
        rintro rfl
        exact eq (add_right_cancel hc)
      exact (no ⟨⟨f b,f y,fun e => eq (add_right_cancel (hc.trans (congrArg (x+·) e.symm)))⟩,
        ⟨g a,g x,fun e => diff (add_right_cancel (hd.trans (congrArg (y+·) e.symm)))⟩⟩).elim

variable {G P I : Type} [AddCommGroup G] [AddCommGroup P] {w : I → G} {E : Set (G × P)}
    (π : P →+ A × B) (move : K → L → G)

def shifts (fg : (B → K) × (A → L)) (p : P) :=
  move (fg.1 (π p).2) (fg.2 (π p).1)

omit [Fintype A] [Fintype B] in
theorem closed {σ : G ≃+ G} {τ : P ≃+ P}
    (u : A ≃+ A) (v : B ≃+ B) (k : K → K) (l : L → L)
    (out : ∀ p, π (τ p) = (u (π p).1,v (π p).2))
    (inp : ∀ x y, σ (move x y) = move (k x) (l y)) :
    ShiftFamily.Closed σ τ (shifts π move) := by
  rintro ⟨f,g⟩
  refine ⟨(k ∘ f ∘ v.symm,l ∘ g ∘ u.symm),fun p => ?_⟩
  simp [shifts,out,inp]

theorem iff_inactive [Fintype I] [Fintype P]
    {σ : G ≃+ G} {τ : P ≃+ P}
    (base : Exact E (offsets w 0)) (inj : Injective w) (stable : ShiftFamily.Stable w σ)
    (rot : ShiftFamily.Closed σ τ (shifts π move)) (onto : Surjective π)
    (c : G → K → A) (d : G → L → B)
    (locality : ∀ z x y, π (output base (z - move x y)) = (c z x,d z y)) :
    ShiftFamily.Pass w σ τ (shifts π move) E ↔
      ∀ z, ¬(Active (c z) ∧ Active (d z)) := by
  rw [ShiftFamily.iff_plain _ _ _ _ inj stable rot]
  have eq (fg : (B → K) × (A → L)) : Exact E (offsets w (shifts π move fg)) ↔
      ∀ z, Bijective (mapPair (c z) (d z) fg.1 fg.2) := by
    let f := fun p : A × B => move (fg.1 p.2) (fg.2 p.1)
    rw [show shifts π move fg = f ∘ π from rfl,ShiftFamily.project base π onto,
      Channel.equation (direct_exact _)]
    simp only [direct_read,comp_apply,f,locality]
    rfl
  simp_rw [eq,← pair]
  exact ⟨fun h z f g => h (f,g) z,fun h fg z => h z fg.1 fg.2⟩

variable (view : P →+ A) (direction : L → G)

noncomputable def lock (x : L) (p : P) := shift (direction x) (view p)

omit [Fintype A] in
theorem locked [Fintype I] [Fintype P]
    {σ : G ≃+ G} {τ : P ≃+ P}
    (base : Exact E (offsets w 0)) (inj : Injective w) (stable : ShiftFamily.Stable w σ)
    (onto : Surjective view) (out : ∀ p, view (τ p) = 0 ↔ view p = 0)
    (inp : ∀ x, ∃ y, σ (direction x) = direction y) :
    ShiftFamily.Pass w σ τ (lock view direction) E ↔
      ∀ z x, view (output base (z - direction x)) = view (output base z) := by
  have rot : ShiftFamily.Closed σ τ (lock view direction) := by
    intro x
    obtain ⟨y,e⟩ := inp x
    refine ⟨y,fun p => ?_⟩
    by_cases h : view p = 0 <;> simp [lock,shift,out,h,e]
  rw [ShiftFamily.iff_plain _ _ _ _ inj stable rot,forall_comm (α := G)]
  apply forall_congr'
  intro l
  rw [show lock view direction l = shift (direction l) ∘ view from rfl,
    ShiftFamily.project base view onto,invariance (direct_exact _)]
  simp only [direct_read,comp_apply]

end QuarterTurns.Gate
