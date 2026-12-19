import QuarterTurns.CircuitWindow

/-! Wire the two clock squares and one private square of a seed to
the input and output groups of the physical circuit. -/
namespace QuarterTurns.Circuit.Layout
open Function Parameters Layers AuxActivity
attribute [local instance] Circuit.primeFact
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) (p q k : Ports N l)

abbrev Value (p : Ports N l) := ZMod (Mod N l p)

def port : D N l →+ Value N l p where
  toFun d := d p
  map_zero' := rfl
  map_add' _ _ := rfl

def pin (x : Value N l p) : D N l :=
  Pi.single (M := Value N l) p x

def inject (x : Value N l p) : W N l := (0,pin N l p x)

variable [NeZero N]
theorem inject_turn (x : Value N l p) : spin N l (inject N l p x) =
    inject N l p ((RotatedClock.unit (basis N l p)).symm x) := by
  refine Prod.ext (map_zero (inputs N l).spinEquiv) ?_
  funext j
  change (RotatedClock.unit (basis N l j)).symm (pin N l p x j) = pin N l p _ j
  by_cases h : j = p
  · subst j; simp [pin]
  · simp [pin,Pi.single_eq_of_ne h]

def view : Guard.View (reply N l) (Tone (Mod N l p) (Mod N l q)) where
  read := (port N l p).prod (port N l q)
  turn := (RotatedClock.unit (basis N l p)).prodCongr (RotatedClock.unit (basis N l q))
  commute _ := rfl

omit [NeZero N] in
theorem triple (pq : p ≠ q) (pk : p ≠ k) (qk : q ≠ k) :
    Surjective ((view N l p q).read.prod (port N l k)) := by
  rintro ⟨⟨a,b⟩,c⟩
  refine ⟨pin N l p a + pin N l q b + pin N l k c,?_⟩
  simp [view,port,pin,Pi.single_eq_of_ne pq,Pi.single_eq_of_ne pk,Pi.single_eq_of_ne qk,
    Pi.single_eq_of_ne pq.symm,Pi.single_eq_of_ne pk.symm,Pi.single_eq_of_ne qk.symm]

def seed (pq : p ≠ q) (pk : p ≠ k) (qk : q ≠ k)
    (m : Clock.Multiplier (Value N l p)) (n : Clock.Multiplier (Value N l q)) :
    AuxActivity.Seed (spin N l) (reply N l) (Mod N l p) (Mod N l q) (Mod N l k) where
  left := m
  right := n
  clock u := inject N l p u.1 + inject N l q u.2
  key := inject N l k
  colour := view N l p q
  beta := port N l k
  onto := triple N l p q k pq pk qk
  clock_turn u := by
    refine ⟨((RotatedClock.unit (basis N l p)).symm u.1,(RotatedClock.unit (basis N l q)).symm u.2),?_⟩
    rw [map_add,inject_turn,inject_turn]
  key_turn u := ⟨_,inject_turn N l k u⟩

end
end QuarterTurns.Circuit.Layout
