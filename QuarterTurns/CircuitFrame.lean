import QuarterTurns.CircuitLayer
import QuarterTurns.Directional

/-! Plug the frame and address squares of the actual circuit into the
directional compiler. The activity and circuit tests remain parameters. -/
namespace QuarterTurns.Circuit.Layout
open Function Parameters Layers Position Copies Bundle
attribute [local instance] Circuit.primeFact
noncomputable section
open scoped Classical

variable (N : ℕ) (l : List Shape)
abbrev length (i : Names N l) := Size N l (.inr i)
abbrev SquareAt (i : Blocks N l) := Sq (Size N l i * Size N l i)

def place (j : Blocks N l) : SquareAt N l j →+ W N l where
  toFun p := ((0,Pi.single (M := SquareAt N l) j p),0)
  map_zero' := by simp
  map_add' x y := by
    refine Prod.ext (Prod.ext (zero_add _).symm ?_) (zero_add _).symm
    funext k
    by_cases h : k = j
    · subst k; simp
    · simp [Pi.single_eq_of_ne h]

def inc (i : Names N l) := place N l (.inr i)

variable [NeZero N]
theorem place_turn (j : Blocks N l) (x : SquareAt N l j) :
    spin N l (place N l j x) = place N l j ((piece N l j).turn x) := by
  refine Prod.ext ?_ (map_zero (Background.input (Mod N l) (basis N l)))
  change (inputs N l).turn (0,Pi.single (M := SquareAt N l) j x) = _
  rw [inputs,Layer.join_turn]
  refine Prod.ext (Layer.turn_zero _) ?_
  funext k
  simp only [aux,Layer.aux_turn]
  by_cases h : k = j
  · subst k; simp [place]
  · simp [place,Pi.single_eq_of_ne h,Layer.turn_zero]

theorem turns (i : Names N l) (x : Sq (length N l i * length N l i)) :
    spin N l (inc N l i x) =
      inc N l i ((line N l i).raised.i*x.1,-(line N l i).raised.i*x.2) := by
  rw [inc,place_turn]
  exact congrArg (place N l (.inr i)) (turn_formula (line N l i).double
    (fun z => ((line N l i).raised.i*z.1,-(line N l i).raised.i*z.2))
    (line N l i).raised.diagonal x)

omit [NeZero N] in
theorem first_slide : Guard.Sliding ((expand N l).comp
    (Core.firstDummy N (P N) (Q N))) (win N l) :=
  slide N l _ Core.first_slide

omit [NeZero N] in
theorem second_slide : Guard.Sliding ((expand N l).comp
    (Core.secondDummy N (P N) (Q N))) (win N l) :=
  slide N l _ Core.second_slide

variable {V H C : Type} {L : V → Type}
    [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)]
    (ok : (∀ v, L v) → Prop) (T : H → Finset (W N l × D N l))
    (rule : C → Rule (spin N l) (reply N l)) (v : C → V) (target : ∀ g, L (v g))
    (i : V) {req : Request L (W N l) (D N l)}

local instance wideFinite : Fintype (Wide N l) := Pi.instFintype
local instance lowFinite : Fintype (Low N l) := Pi.instFintype

theorem compile [Finite H] [Finite C]
    (make : ∀ F : ∀ j, Ordinary.Data (Alphabet L (W N l) j),
      Nonempty (Constraint F (win N l) (spin N l) (reply N l) req))
    (force : Forced (win N l) ok T rule v target (inc N l none) i)
    (valid : ∀ h, (T h).Nonempty) :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ InFrame (win N l) ok T rule v target (pos N l)
        (line N l none).raised (inc N l none) (turns N l none) i req) := by
  let _ : Nontrivial (W N l) := by
    let x : W N l := (((0,(lift (1 : ZMod (P N)),0),0),0),0)
    refine ⟨0,x,fun e => ?_⟩
    have he := congrArg (fun w : W N l => low (P N) w.1.1.2.1.1) e
    simp [x] at he
  exact directional (quotient N l) (win N l) ok T rule v target (pos N l)
    (off N l) (rotation N l) (loc N l) (stable N l) make
    (line N l none).raised (inc N l none) (turns N l none) i force valid

end
end QuarterTurns.Circuit.Layout
