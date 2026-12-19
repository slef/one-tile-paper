import QuarterTurns.Gate

/-! A directional invariance test. The two orientations move the guard
and the observed channel together. Rotating either one independently
would impose the unwanted perpendicular invariance. -/
namespace QuarterTurns.Guard
open Function Channel Lift QuarterTurns.Frame
variable {G P B A D K L : Type} [AddCommGroup G] [AddCommGroup P]
    [AddCommGroup A] [AddCommGroup D] {σ : G ≃+ G} {τ : P ≃+ P}

/-- A parametrized family of shifts with its perpendicular partner.
The parametrization need not be additive, e.g. for lifted low digits. -/
structure Lines (σ : G ≃+ G) (K : Type) where
  dir : Bool → K → G
  next : Bool → K → K
  turn : ∀ b k, σ (dir b k) = dir (!b) (next b k)
  origin : ∀ b, ∃ k, dir b k = 0

def lines (sq : ∀ x, σ (σ x) = -x) [Neg K] [Zero K] (f : K → G)
    (inv : ∀ k, f (-k) = -f k) (zero : f 0 = 0) : Lines σ K where
  dir b k := if b then σ (f k) else f k
  next b k := if b then -k else k
  turn := by intro b k; cases b <;> simp [sq,inv]
  origin := by intro b; exact ⟨0,by simp [zero]⟩

structure View (τ : P ≃+ P) (A : Type) [AddCommGroup A] where
  read : P →+ A
  turn : A ≃+ A
  commute : ∀ p, read (τ p) = turn (read p)

variable (a : View τ A) (d : View τ D) (r : Lines σ K) (u : Lines σ L)

def joint := a.read.prod d.read

def move (b : Bool) (k : K) (l : L) := r.dir b k + u.dir b l

abbrev Index (A D K L : Type) := Bool × (D → K) × (A → L)

def shifts (i : Index A D K L) := Gate.shifts (joint a d) (move r u i.1) i.2

theorem closed : ShiftFamily.Closed σ τ (shifts a d r u) := by
  rintro ⟨b,f,g⟩
  refine ⟨(!b,r.next b ∘ f ∘ d.turn.symm,u.next b ∘ g ∘ a.turn.symm),fun p => ?_⟩
  simp [shifts,Gate.shifts,joint,move,r.turn,u.turn,a.commute,d.commute]

variable {w : B → G} {E : Set (G × P)}

noncomputable def signal (base : Exact E (offsets w 0)) (b : Bool) (z : G) (k : K) :=
  a.read (output base (z - r.dir b k))

def Lit (base : Exact E (offsets w 0)) (b : Bool) :=
  ∃ z, Active (signal a r base b z)

def Fixed (base : Exact E (offsets w 0)) (b : Bool) :=
  ∀ z k, signal a r base b z k = a.read (output base z)

theorem fixed_iff (base : Exact E (offsets w 0)) (b : Bool) :
    Fixed a r base b ↔ ¬ Lit a r base b := by
  constructor
  · rintro h ⟨z,k,l,ne⟩
    exact ne ((h z k).trans (h z l).symm)
  · intro h z k
    obtain ⟨l,hl⟩ := r.origin b
    by_contra ne
    exact h ⟨z,k,l,by simpa [signal,hl] using ne⟩

/-- Independence allows two witnesses at different points to be tested
at a single target. -/
def Separate (base : Exact E (offsets w 0)) :=
  ∀ b x y, ∃ z, signal a r base b z = signal a r base b x ∧
    signal d u base b z = signal d u base b y

def Cross (base : Exact E (offsets w 0)) :=
  ∀ b, Fixed a u base b ∧ Fixed d r base b

variable [Fintype B] [Fintype P] [Fintype A] [Fintype D]
    (inj : Injective w) (stable : ShiftFamily.Stable w σ) (onto : Surjective (joint a d))

include inj stable onto in
theorem local_iff (base : Exact E (offsets w 0)) (cross : Cross a d r u base) :
    ShiftFamily.Pass w σ τ (shifts a d r u) E ↔
      ∀ b z, ¬ (Active (signal a r base b z) ∧ Active (signal d u base b z)) := by
  rw [ShiftFamily.iff_plain _ _ _ _ inj stable (closed a d r u)]
  have loc (b z k l) : joint a d (output base (z - move r u b k l)) =
      (signal a r base b z k,signal d u base b z l) := by
    refine Prod.ext ?_ ?_
    · rw [move,← sub_sub]
      exact (cross b).1 _ _
    · rw [move,add_comm,← sub_sub]
      exact (cross b).2 _ _
  have eq (b : Bool) (f : D → K) (g : A → L) :
      Exact E (offsets w (shifts a d r u (b,f,g))) ↔
        ∀ z, Bijective (Gate.mapPair (signal a r base b z) (signal d u base b z) f g) := by
    let m := fun e : A × D => move r u b (f e.2) (g e.1)
    rw [show shifts a d r u (b,f,g) = m ∘ joint a d from rfl,
      ShiftFamily.project base _ onto,Channel.equation (direct_exact _)]
    simp only [direct_read,comp_apply,m,loc]
    rfl
  simp only [Prod.forall,eq,← Gate.pair]
  exact ⟨fun h b z f g => h b f g z,fun h b f g z => h b z f g⟩

include inj stable onto in
theorem guarded (base : Exact E (offsets w 0)) (cross : Cross a d r u base)
    (sep : Separate a d r u base) :
    ShiftFamily.Pass w σ τ (shifts a d r u) E ↔
      ∀ b, Lit a r base b → Fixed d u base b := by
  rw [local_iff a d r u inj stable onto base cross]
  simp only [fixed_iff]
  constructor
  · rintro h b ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨z,e,f⟩ := sep b x y
    exact h b z ⟨e.symm ▸ hx,f.symm ▸ hy⟩
  · exact fun h b z p => h b ⟨z,p.1⟩ ⟨z,p.2⟩

end QuarterTurns.Guard
