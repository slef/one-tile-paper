import QuarterTurns.AuxActivity

/-! The position activity equation omits two window offsets at once,
the dummy low digit and the private high output. No additivity of
the low-digit lift is needed, including at a wrap. -/
namespace QuarterTurns.PositionActivity
open Function Channel Lift Position AuxActivity
noncomputable section
variable {W B D : Type} [AddCommGroup W] [AddCommGroup B] [AddCommGroup D]
    {s : W ≃+ W} {t : D ≃+ D} {a b k p : ℕ} [Fact a.Prime] [Fact b.Prime]
    [NeZero k] [NeZero p] {w : B → W}

structure Seed (s : W ≃+ W) (t : D ≃+ D) (a b k : ℕ)
    [Fact a.Prime] [Fact b.Prime] [NeZero k] where
  left : Clock.Multiplier (ZMod a)
  right : Clock.Multiplier (ZMod b)
  clock : Tone a b → W
  key : Coord k →+ W
  colour : Guard.View t (Tone a b)
  onto : Surjective colour.read
  clock_turn : ∀ x, ∃ y, s (clock x) = clock y

namespace Seed
variable (c : Seed s t a b k) (slot : WindowTest.Slot w (Digit p × Digit k))
    (line : Digit p → W) (dummy : Coord p →+ W)

def batch (u : Tone a b × Digit p × Digit k) : W × Tone a b :=
  ((line u.2.1 + c.key (lift u.2.2)) + dummy (lift (-u.2.1)) +
    c.clock (Clock.rho c.left c.right u.1),Clock.e c.left u.1)

variable [Fintype B] [Fintype D]
open scoped Classical

def tests : Option (Tone a b) → Finset (W × D)
  | none => slot.test c.colour.read (c.batch line dummy)
  | some h => ShiftFamily.test w (Gate.lock c.colour.read c.clock) h

theorem valid (i) : (c.tests slot line dummy i).Nonempty := by
  cases i
  · exact slot.nonempty _ _ c.onto
  · exact Ordinary.imageOf_nonempty _

variable {E : Set (W × D)} (base : Exact E (offsets w 0))

def Pass (E : Set (W × D)) :=
  ∀ i j, Exact E (fun x : ↥(c.tests slot line dummy i) => Orbit.spin (Prod.map s t) j x.val)

theorem fires (inj : Injective w) (stable : ShiftFamily.Stable w s)
    (small : p < b) (nd : ¬ a ∣ p)
    (pass : c.Pass slot line dummy E)
    (quiet : ∀ z i, c.colour.read (output base (z - dummy (high i))) =
      c.colour.read (output base z)) (slide : Guard.Sliding dummy w) (z : W) :
    ∃ v, Frame.Active (fun u : Digit k =>
      c.colour.read (output base (z - line v - c.key (lift u)))) := by
  have locked := (Gate.locked _ c.clock base inj stable c.onto
    (fun p => by rw [c.colour.commute,c.colour.turn.map_eq_zero_iff]) c.clock_turn).mp
    (fun x => pass (some x))
  have inv := slot.decode _ (c.batch line dummy) base c.onto rfl (pass none 0) z
  let f := slot.result c.colour.read (c.batch line dummy) base z
  let g := fun v (u : Digit k) => c.colour.read (output base (z - line v - c.key (lift u)))
  have eq : f = (fun q : Tone a b × Digit p × Digit k =>
      (g q.2.1 q.2.2 + Clock.e c.left q.1,(f q).2)) := by
    funext q
    refine Prod.ext ?_ rfl
    change Clock.e c.left q.1 + c.colour.read (output base
      (z - (line q.2.1 + c.key (lift q.2.2) + dummy (lift (-q.2.1)) +
        c.clock (Clock.rho c.left c.right q.1)))) = _
    rw [← sub_sub,locked,← sub_sub,← sub_sub,sub_eq_add_neg,← map_neg,
      Guard.phase dummy slide base c.colour.read quiet,add_comm]
  change Bijective f at inv
  rw [eq] at inv
  exact Clock.activity_of_bijective c.left g (by simpa using small) (by simpa using nd)
    (fun d v u => (f (d,v,u)).2) inv

end Seed
end
end QuarterTurns.PositionActivity
