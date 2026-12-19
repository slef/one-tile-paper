import QuarterTurns.Shear
import QuarterTurns.Stable

/-! The auxiliary part of T₀ is an exact transversal test. This gives
both the graph description and a construction with two position squares. -/
namespace QuarterTurns.Graph
open Function Layers Position Lift Orbit

variable {A B G A' B' G' : Type} [AddCommGroup G] [AddCommGroup B]
    [AddCommGroup G'] [AddCommGroup B']

structure Split (u : A → G) (t : B → G) : Prop where
  add : ∀ b c, t (b+c) = t b + t c
  bij : Bijective (fun p : A × B => u p.1 - t p.2)

variable {u : A → G} {t : B → G} {u' : A' → G'} {t' : B' → G'}

theorem Split.prod (h : Split u t) (h' : Split u' t') :
    Split (Prod.map u u') (Prod.map t t') where
  add := fun b c => Prod.ext (h.add b.1 c.1) (h'.add b.2 c.2)
  bij := (h.bij.prodMap h'.bij).comp (Equiv.prodProdProdComm A A' B B').bijective

def graph (u : A → G) (t : B → G) (f : A → B) : Set G := Set.range (fun i => u i + t (f i))

theorem Split.neg (h : Split u t) (x : B) : t (-x) = -t x := by
  have zero : t 0 = 0 := by simpa using h.add 0 0
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add,neg_add_cancel,zero]

theorem Split.mem (h : Split u t) (f : A → B) (a : A) (b : B) :
    u a - t b ∈ graph u t f ↔ b = -f a := by
  constructor
  · rintro ⟨i,hi⟩
    have e : (i,-f i) = (a,b) := h.bij.1 (by simpa [h.neg] using hi)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · rintro rfl
    exact ⟨a,by simp [h.neg]⟩

theorem Split.exact (h : Split u t) (f : A → B) : Exact (graph u t f) t := by
  intro z
  obtain ⟨⟨a,b⟩,rfl⟩ := h.bij.2 z
  simp only [sub_sub,← h.add,h.mem]
  exact ⟨-f a-b,by abel,fun x hx => by rw [← hx]; abel⟩

theorem Split.iff_graph (h : Split u t) (S : Set G) :
    Exact S t ↔ ∃ f, S = graph u t f := by
  constructor
  · intro test
    choose g hg using fun i => (test (u i)).exists
    refine ⟨fun i => -g i,?_⟩
    ext z
    obtain ⟨⟨a,b⟩,rfl⟩ := h.bij.2 z
    rw [h.mem,neg_neg]
    change u a - t b ∈ S ↔ b = g a
    exact ⟨fun hb => (test _).unique hb (hg a),fun e => e.symm ▸ hg a⟩
  · rintro ⟨f,rfl⟩
    exact h.exact f

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem ordinary (x : Sq L) : Split id (Layers.ordinary x).offset := by
  refine ⟨fun _ _ => (add_zero 0).symm,?_⟩
  change Bijective (fun p : Sq L × Unit => p.1 - (0 : Sq L))
  simp only [sub_zero]
  exact (Equiv.prodPUnit _).bijective

theorem single : Split (auxiliary L).target (auxiliary L).offset where
  add := fun _ _ => Prod.ext (add_zero 0).symm rfl
  bij := (auxiliary L).transversal

theorem double : Split (paired L).target (paired L).offset where
  add := fun b c => Prod.ext (high_add b.2 c.2) (high_add b.1 c.1)
  bij := (paired L).transversal

variable {p q : ℕ} [NeZero p] [NeZero q]

def solution (u : A → G) (t : B → G) (f : Digit p → Digit q → A → B)
    (Z : Digit p → Sq (q*q) × G → Digit p) (W : Digit p → Digit q → G → Digit q) :=
  Shear.graph (fun i => Shear.graph (fun j => graph u t (f i j)) (W i)) Z

theorem basic (h : Split u t) (f : Digit p → Digit q → A → B)
    (Z : Digit p → Sq (q*q) × G → Digit p) (W : Digit p → Digit q → G → Digit q) :
    Exact (solution u t f Z W) (Shear.windows (L := p) (Shear.windows (L := q) t)) := by
  rw [solution,Shear.exact_iff]
  intro i
  rw [Shear.exact_iff]
  exact fun j => h.exact (f i j)

variable {X Y : Type}

/-- Unique indexing by the records turns each additional equation into
a bijectivity check on the record index and the offset index. -/
theorem range_test {r : X → G} (hr : Injective r) (w : Y → G) :
    Exact (Set.range r) w ↔ Bijective (fun p : X × Y => r p.1 + w p.2) := by
  constructor
  · intro test
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ eq
      change r i + w a = r j + w b at eq
      have ab := (test (r i + w a)).unique (y₁ := a) (y₂ := b)
        ⟨i,by simp⟩ ⟨j,by rw [eq,add_sub_cancel_right]⟩
      subst b
      exact Prod.ext (hr (add_right_cancel eq)) rfl
    · intro z
      obtain ⟨a,⟨i,hi⟩,_⟩ := test z
      exact ⟨(i,a),eq_sub_iff_add_eq.mp hi⟩
  · intro bij z
    obtain ⟨⟨i,a⟩,eq⟩ := bij.2 z
    refine ⟨a,⟨i,eq_sub_iff_add_eq.mpr eq⟩,?_⟩
    rintro b ⟨j,hj⟩
    exact (Prod.mk.inj (bij.1 (a₁ := (j,b)) (a₂ := (i,a))
      ((eq_sub_iff_add_eq.mp hj).trans eq.symm))).2

theorem Split.indexed (h : Split u t) (f : A → B) :
    Injective (fun i => u i + t (f i)) := by
  intro i j e
  exact (Prod.mk.inj (h.bij.1 (a₁ := (i,-f i)) (a₂ := (j,-f j))
    (by simpa [h.neg] using e))).1

def extend (r : Digit L → X → G) (Z : Digit L → G → Digit L)
    (x : Digit L × Digit L × X) : Sq (L*L) × G :=
  let y := r x.1 x.2.2
  (record x.1 x.2.1 (Z x.1 y),y)

omit [AddCommGroup G] in
theorem extend_inj (r : Digit L → X → G) (Z : Digit L → G → Digit L)
    (inj : ∀ i, Injective (r i)) : Injective (extend r Z) := by
  rintro ⟨i,j,x⟩ ⟨k,l,y⟩ e
  simp only [extend,record,Prod.mk.injEq] at e
  obtain ⟨⟨a,b⟩,c⟩ := e
  obtain rfl := high_injective a
  obtain rfl := inj i c
  rw [high_injective (add_right_cancel b)]

omit [NeZero L] [AddCommGroup G] in
theorem extend_range (r : Digit L → X → G) (Z : Digit L → G → Digit L) :
    Set.range (extend r Z) = Shear.graph (fun i => Set.range (r i)) Z := by
  ext ⟨z,y⟩
  constructor
  · rintro ⟨⟨v,w,x⟩,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨v,w,⟨x,rfl⟩,rfl⟩
  · rintro ⟨v,w,⟨x,hx⟩,hz⟩
    change r v x = y at hx
    subst y
    exact ⟨(v,w,x),Prod.ext hz.symm rfl⟩

abbrev Index (p q : ℕ) (A : Type) := Digit p × Digit p × Digit q × Digit q × A

def enumerate (u : A → G) (t : B → G) (f : Digit p → Digit q → A → B)
    (Z : Digit p → Sq (q*q) × G → Digit p) (W : Digit p → Digit q → G → Digit q) :=
  extend (fun i => extend (fun j a => u a + t (f i j a)) (W i)) Z

theorem test_iff (h : Split u t) (f : Digit p → Digit q → A → B)
    (Z : Digit p → Sq (q*q) × G → Digit p) (W : Digit p → Digit q → G → Digit q)
    (w : Y → Sq (p*p) × Sq (q*q) × G) :
    Exact (solution u t f Z W) w ↔
      Bijective (fun x : Index p q A × Y => enumerate u t f Z W x.1 + w x.2) := by
  have inj : Injective (enumerate u t f Z W) :=
    extend_inj _ _ (fun i => extend_inj _ _ fun j => h.indexed (f i j))
  rw [← range_test inj w]
  simp only [enumerate,extend_range,solution,graph]

variable {M H I : Type} [Nonempty M] [Fintype B] [Nonempty B] [Fintype G] [Fintype I]

/-- End-to-end sufficiency for an explicit graph. The remaining proof
obligations are the other tests' inversions and respecting bar tilings. -/
theorem tile_of_bijections (h : Split u t) (f : Digit p → Digit q → A → B)
    (Z : Digit p → Sq (q*q) × G → Digit p) (W : Digit p → Digit q → G → Digit q)
    (F : Layer (Sq (p*p) × Sq (q*q) × G) M (Sq p × Sq q × B) H)
    (stable : F.Stable) (base : F.offset = Shear.windows (Shear.windows t))
    (T : I → Finset (Sq (p*p) × Sq (q*q) × G)) (valid : ∀ i, (T i).Nonempty)
    (checks : ∀ i k, Bijective (fun x : Index p q A × ↥(T i) =>
      enumerate u t f Z W x.1 + spin F.turn k x.2.val))
    (planes : ∀ h₀ : Exact (solution u t f Z W) F.offset,
      ∀ a, ∃ P, Read.Respects (F.record h₀ a) P) :
    Tiles (F.batch T valid).plan.tile := by
  have zero : Exact (solution u t f Z W) F.offset := by rw [base]; exact basic h f Z W
  have tests : F.Tests T (solution u t f Z W) :=
    ⟨stable.rotations zero,fun i k => (test_iff h f Z W _).mpr (checks i k)⟩
  exact (F.one_tile T valid).mpr ⟨_,tests,planes zero⟩

end QuarterTurns.Graph
