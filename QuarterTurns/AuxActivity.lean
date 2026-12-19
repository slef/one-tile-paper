import QuarterTurns.WindowTest

/-! Auxiliary activity on a shared window cover. The lock family
removes clock dependence and the batch test forces the private input
to matter somewhere on every line. -/
namespace QuarterTurns.AuxActivity
open Function Channel Lift Bundle Orbit WindowTest
noncomputable section
variable {W B D : Type} [AddCommGroup W] [AddCommGroup B] [AddCommGroup D]
    {s : W ≃+ W} {t : D ≃+ D} {a b k : ℕ} [Fact a.Prime] [Fact b.Prime] [NeZero k]

abbrev Tone (a b : ℕ) := ZMod a × ZMod b

structure Seed (s : W ≃+ W) (t : D ≃+ D) (a b k : ℕ)
    [Fact a.Prime] [Fact b.Prime] [NeZero k] where
  left : Clock.Multiplier (ZMod a)
  right : Clock.Multiplier (ZMod b)
  clock : Tone a b → W
  key : ZMod k → W
  colour : Guard.View t (Tone a b)
  beta : D →+ ZMod k
  onto : Surjective (colour.read.prod beta)
  clock_turn : ∀ x, ∃ y, s (clock x) = clock y
  key_turn : ∀ x, ∃ y, s (key x) = key y

namespace Seed
variable (c : Seed s t a b k) {V : Type} [AddCommGroup V] {w : B → W}
    (slot : Slot w V) (line : V → W)

theorem colour_onto : Surjective c.colour.read := by
  intro u
  obtain ⟨d,h⟩ := c.onto (u,0)
  exact ⟨d,congrArg Prod.fst h⟩

def rule : Rule s t where
  Q := Tone a b
  L := ZMod k
  observe := c.colour.read
  onto := c.colour_onto
  rotate := c.colour.turn
  out := c.colour.commute
  dir := c.key
  next x := (c.key_turn x).choose
  inp x := (c.key_turn x).choose_spec

def batch (p : Tone a b × V × ZMod k) : W × Tone a b × ZMod k :=
  ((line p.2.1 + c.key p.2.2) + c.clock (Clock.rho c.left c.right p.1),
    Clock.e c.left p.1,0)

variable [Fintype B] [Fintype V] [Fintype D]
open scoped Classical

def tests : Option (Tone a b) → Finset (W × D)
  | none => slot.test (c.colour.read.prod c.beta) (c.batch line)
  | some h => ShiftFamily.test w (Gate.lock c.colour.read c.clock) h

theorem valid (i) : (c.tests slot line i).Nonempty := by
  cases i
  · exact slot.nonempty _ _ c.onto
  · exact Ordinary.imageOf_nonempty _

variable {E : Set (W × D)} (base : Exact E (offsets w 0))

def Pass (E : Set (W × D)) :=
  ∀ i j, Exact E (fun x : ↥(c.tests slot line i) => spin (Prod.map s t) j x.val)

theorem locked (inj : Injective w) (stable : ShiftFamily.Stable w s)
    (pass : c.Pass slot line E) :
    ∀ z x, c.colour.read (output base (z - c.clock x)) = c.colour.read (output base z) :=
  (Gate.locked _ _ base inj stable c.colour_onto
    (fun p => by rw [c.colour.commute,c.colour.turn.map_eq_zero_iff]) c.clock_turn).mp
    (fun x => pass (some x))

def order : (Tone a b × ZMod k) × V ≃ Tone a b × V × ZMod k where
  toFun p := (p.1.1,p.2,p.1.2)
  invFun p := ((p.1,p.2.2),p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem fires (inj : Injective w) (stable : ShiftFamily.Stable w s)
    (small : Fintype.card V < b) (nd : ¬ a ∣ Fintype.card V)
    (pass : c.Pass slot line E) (z : W) :
    Guard.Fires c.rule base (fun v => z-line v) := by
  have inv := slot.decode _ (c.batch line) base c.onto
    (by simp [Fintype.card_prod,Nat.mul_comm,Nat.mul_left_comm])
    (pass none 0) z
  let f := order ∘ slot.result (c.colour.read.prod c.beta) (c.batch line) base z
  have hf : Bijective f := order.bijective.comp inv
  let _ : Nonempty c.rule.L := ⟨(0 : ZMod k)⟩
  refine Guard.fires_of_test c.rule base _ c.left id (by simpa using small)
    (by simpa using nd) (fun d v l => (f (d,v,l)).2) ?_
  refine Eq.mp (congrArg Bijective (show f = _ from funext (fun p => Prod.ext ?_ rfl))) hf
  change Clock.e c.left p.1 + c.colour.read (output base
    (z - (line p.2.1 + c.key p.2.2 + c.clock (Clock.rho c.left c.right p.1)))) =
    c.colour.read (output base (z - line p.2.1 - c.key p.2.2)) + Clock.e c.left p.1
  rw [← sub_sub,← sub_sub,c.locked slot line base inj stable pass,add_comm]

end Seed
end
end QuarterTurns.AuxActivity
