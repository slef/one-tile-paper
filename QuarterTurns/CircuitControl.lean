import QuarterTurns.CircuitSeed

/-! The two controls on each axis share one auxiliary high output.
The frame controls vary t and the address controls vary u. -/
namespace QuarterTurns.Circuit.Layout
open Function Parameters Layers AuxActivity Number Position Channel Lift Bundle
attribute [local instance] Circuit.primeFact
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) (i : Names N l)

def data : AxisData N (start (name i)) :=
  match i with
  | none => Classical.choice (AxisData.supply N _)
  | some a => axisData a

abbrev Letter := ZMod (length N l i)

def firstPort (j : Bool) : Ports N l :=
  .inr ⟨(i,if j then 2 else 1),by cases j <;> simp⟩

def secondPort (j : Bool) : Ports N l :=
  .inr ⟨(i,if j then 6 else 5),by cases j <;> simp⟩

def privatePort (j : Bool) : Ports N l :=
  .inr ⟨(i,if j then 9 else 8),by cases j <;> simp⟩

abbrev small (j : Bool) := Mod N l (firstPort N l i j)
abbrev large (j : Bool) := Mod N l (secondPort N l i j)
abbrev key (j : Bool) := Mod N l (privatePort N l i j)

variable [NeZero N]
def control (j : Bool) : AuxActivity.Seed (spin N l) (reply N l)
    (small N l i j) (large N l i j) (key N l i j) :=
  seed N l (firstPort N l i j) (secondPort N l i j) (privatePort N l i j)
    (by cases j <;> simp [firstPort,secondPort])
    (by cases j <;> simp [firstPort,privatePort])
    (by cases j <;> simp [secondPort,privatePort])
    (match j with
      | false => (data N l i).control.m
      | true => (data N l i).control.u)
    (match j with
      | false => (data N l i).control.n
      | true => (data N l i).control.v)

def allowed (j : Bool) (x : Letter N l i) : Prop :=
  if j then (data N l i).control.choices.separate.secondLive x
  else (data N l i).control.choices.separate.firstLive x

omit [NeZero N] in
theorem disjoint (x : Letter N l i) :
    ¬ (allowed N l i false x ∧ allowed N l i true x) :=
  (data N l i).control.choices.disjoint x

omit [NeZero N] in
theorem sizes (j : Bool) :
    Fintype.card (Letter N l i) < large N l i j ∧
    ¬ small N l i j ∣ Fintype.card (Letter N l i) := by
  rw [ZMod.card]
  have ok (r s : ℕ) (h : r < 3) (g : 3 < s) :
      prime N (start (name i)+3) < prime N (start (name i)+s) ∧
      ¬ prime N (start (name i)+r) ∣ prime N (start (name i)+3) := by
    refine ⟨increasing N (by omega),?_⟩
    exact (isPrime N _).coprime_iff_not_dvd.mp (Parameters.coprime _ (by omega))
  cases j
  · exact ok 1 5 (by decide) (by decide)
  · exact ok 2 6 (by decide) (by decide)

attribute [local instance] lowFinite wideFinite
abbrev Test := Σ j : Bool, Option (Tone (small N l i j) (large N l i j))

def test (a : Test N l i) :=
  (control N l i a.1).tests (slot N l i i.isSome) (step N l i i.isSome) a.2

theorem valid (a : Test N l i) : (test N l i a).Nonempty :=
  (control N l i a.1).valid _ _ _

abbrev Ban := Σ j : Bool, {x : Letter N l i // ¬ allowed N l i j x}

def restriction (a : Ban N l i) := (control N l i a.1).rule

variable {E : Set (W N l × D N l)} (base : Exact E (offsets (win N l) 0))
    (pass : ∀ a r, Exact E (fun z : ↥(test N l i a) =>
      Orbit.spin (Prod.map (spin N l) (reply N l)) r z.val))

include pass in
theorem fires (j : Bool) (z : W N l) :
    Guard.Fires (control N l i j).rule base (fun u => z-step N l i i.isSome u) := by
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  exact (control N l i j).fires (slot N l i i.isSome) _ base inj rot
    (sizes N l i j).1 (sizes N l i j).2 (fun a => pass ⟨j,a⟩) z

include pass in
theorem change (a : W N l → Letter N l i)
    (rules : ∀ g, (restriction N l i g).Condition base a g.2.val) :
    ∃ z p, a (z-inc N l i p) ≠ a z := by
  exact Guard.frame_change (control N l i false).rule base (control N l i true).rule
    (inc N l i) 0 (fun u => -axis i.isSome (lift u)) (disjoint N l i)
    (fun x hx => rules ⟨false,x,hx⟩) (fun x hx => rules ⟨true,x,hx⟩)
    (by simpa [sub_eq_add_neg,step] using fires N l i base pass false 0)
    (by simpa [sub_eq_add_neg,step] using fires N l i base pass true 0)

end
end QuarterTurns.Circuit.Layout
