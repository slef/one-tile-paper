import QuarterTurns.RotatedClock

/-! Local position-seed inversion in the product of the position square,
the clock output and the full private square. Both private digits and the
free high offset are present. The same record is used in all four turns. -/
namespace QuarterTurns.PositionSeed
open Function Position Layers Blocks
open Orbit (spin)

variable {p r : ℕ} [NeZero p] [NeZero r]
variable {A B I J V : Type} [AddCommGroup A] [AddCommGroup B]

abbrev Source (p r : ℕ) (A B : Type) :=
  Digit p × Digit p × Digit p × Digit p × (A × B) × Digit r × Digit r × Coord r
abbrev Target (p r : ℕ) (A B : Type) :=
  Sq (p*p) × (A × B) × Sq (r*r)

def neg (k : Fin 4) := decide (k = 2 ∨ k = 3)

def shift (k : Fin 4) (t j : Digit p) :=
  spin rot k (high t + lift j,lift (-t))

def free (k : Fin 4) (z : Coord r) := spin rot k (z,0)

omit [NeZero r] in
theorem free_inj (k : Fin 4) : Injective (free (r := r) k) := by
  intro x y he
  fin_cases k <;> simpa [free,spin,rot] using he

variable (L : Seed.Layout V A) (src dst : Digit p ≃ V)
    (P : Digit r ≃ Slot I J A B) (C : Blocks.Clock A B) (s : A × B)

def useful (v : Digit p) (x y : Digit r) :=
  L.colour P (src v) x + label (P y)

def privateSquare (v : Digit p) (x y : Digit r) (clock : A × B) : Sq (r*r) :=
  (high (P.symm (advance clock (P y))) + lift x,
    high (L.privateOut P (src v) x clock) + lift y)

def batch (k : Fin 4) (u : Source p r A B) : Target p r A B :=
  let (v,w,t,j,d,x,y,z) := u
  let clock := s - C.ρ d
  let line := dst.symm (L.move clock.1 (src v))
  (record v w line + shift k t j,
    C.e d + useful L src P v x y,privateSquare L src P v x y clock + free k z)

def even (rev : Bool) (y : Digit r) :=
  parallelMap (L := p) (X := (A × B) × Digit r) rev
    (fun v x => L.Z C s src dst v x.1)
    (fun v x => let t := L.output C s P (src v) x.1 x.2
                (t.1+label (P y),t.2))

def odd (rev : Bool) (x : Digit r) :=
  perpendicularMap (L := p) (X := (A × B) × Digit r) rev
    (fun v y => L.Z C s src dst v y.1)
    (fun v y => let t := run C s P P y.1 y.2
                (t.1+L.colour P (src v) x,t.2))

def see (swap : Bool) (u : Target p r A B) :=
  (u.1.1,u.1.2,u.2.1,if swap then u.2.2.1 else u.2.2.2)

def expose (w : Targets p ((A × B) × Digit r)) (fixed : Digit r) :=
  (w.1,w.2.1,w.2.2.1,high w.2.2.2 + lift fixed)

omit [NeZero p] [AddCommGroup A] [AddCommGroup B] in
theorem exposed {u v : Targets p ((A × B) × Digit r)} {a b : Digit r}
    (e : expose u a = expose v b) : a = b ∧ u = v := by
  simp only [expose,Prod.mk.injEq] at e
  have eq := Window.digits.1 (a₁ := (u.2.2.2,a)) (a₂ := (v.2.2.2,b)) e.2.2.2
  obtain ⟨f,g⟩ := Prod.mk.inj eq
  exact ⟨g,Prod.ext e.1 (Prod.ext e.2.1 (Prod.ext e.2.2.1 f))⟩

omit [NeZero p] [NeZero r] in
theorem see_even (k : Fin 4) (hk : k = 0 ∨ k = 2)
    (v w t j : Digit p) (d : A × B) (x y : Digit r) (z : Coord r) :
    see false (batch L src dst P C s k (v,w,t,j,d,x,y,z)) =
      expose (even L src dst P C s (neg k) y (v,w,t,j,d,x)) y := by
  rcases hk with rfl|rfl <;>
    simp [see,batch,expose,even,neg,shift,free,spin,rot,parallelMap,Seed.Layout.Z,
      Seed.Layout.output,useful,privateSquare,signed,add_assoc]

omit [NeZero p] [NeZero r] in
theorem see_odd (k : Fin 4) (hk : k = 1 ∨ k = 3)
    (v w t j : Digit p) (d : A × B) (x y : Digit r) (z : Coord r) :
    see true (batch L src dst P C s k (v,w,t,j,d,x,y,z)) =
      expose (odd L src dst P C s (neg k) x (v,w,t,j,d,y)) x := by
  rcases hk with rfl|rfl <;>
    simp [see,batch,expose,odd,neg,shift,free,spin,rot,perpendicularMap,Seed.Layout.Z,
      run,useful,privateSquare,signed,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

variable [Fintype A] [Fintype B]

theorem invert (k : Fin 4) : Bijective (batch L src dst P C s k) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · rintro ⟨v,w,t,j,d,x,y,z⟩ ⟨v',w',t',j',d',x',y',z'⟩ he
    have same : (v,w,t,j,d,x,y) = (v',w',t',j',d',x',y') := by
      by_cases hk : k = 0 ∨ k = 2
      · have e := congrArg (see false) he
        rw [see_even _ _ _ _ _ _ k hk,see_even _ _ _ _ _ _ k hk] at e
        obtain ⟨rfl,e⟩ := exposed e
        have h := (L.parallel C s P src dst (neg k) (label (P y))).1 e
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,trivial⟩
      · have hk' : k = 1 ∨ k = 3 := by omega
        have e := congrArg (see true) he
        rw [see_odd _ _ _ _ _ _ k hk',see_odd _ _ _ _ _ _ k hk'] at e
        obtain ⟨rfl,e⟩ := exposed e
        have inj : Injective (odd L src dst P C s (neg k) x) :=
          (odd_batch C s (neg k) P P (fun v => L.colour P (src v) x)
            (fun v y => L.Z C s src dst v y.1)).1
        have h := inj e
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,trivial,h.2.2.2.2.2⟩
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := same
    have hz := (Prod.mk.inj (Prod.mk.inj he).2).2
    rw [free_inj k (add_left_cancel hz)]
  · simp only [Source,Target,Sq,Digit,Coord,Fintype.card_prod,ZMod.card]
    ring

end QuarterTurns.PositionSeed
