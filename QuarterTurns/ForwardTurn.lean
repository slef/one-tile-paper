import QuarterTurns.ForwardTests
import QuarterTurns.TurnBatch

/-! Projections of the physical rotations, including the opposite
actions on the clock inputs and outputs. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
abbrev S (r : Fin 4) := power (spin N l) r
abbrev R (r : Fin 4) := power (reply N l) r

variable (r : Fin 4)
theorem core_spin (z : W N l) : (spin N l z).1.1 =
    (rot z.1.1.1,rot z.1.1.2.1,rot z.1.1.2.2) := by
  change ((inputs N l).turn z.1).1 = _
  rw [inputs,Layer.join_turn]
  exact Core.turn _ _

theorem core_power (z : W N l) : (S N l r z).1.1 =
    (Orbit.spin rot r z.1.1.1,Orbit.spin rot r z.1.1.2.1,Orbit.spin rot r z.1.1.2.2) := by
  fin_cases r <;> simp only [S,power,Orbit.spin,AddEquiv.trans_apply,AddEquiv.refl_apply,
    core_spin]

theorem block_spin (z : W N l) (i : Blocks N l) :
    (spin N l z).1.2 i = (piece N l i).turn (z.1.2 i) := by
  change ((inputs N l).turn z.1).2 i = _
  rw [inputs,Layer.join_turn]
  exact Layer.aux_turn _ _ _ _ _

theorem block_power (z : W N l) (i : Blocks N l) :
    (S N l r z).1.2 i = Orbit.spin (piece N l i).turn r (z.1.2 i) := by
  fin_cases r <;> simp only [S,power,Orbit.spin,AddEquiv.trans_apply,AddEquiv.refl_apply,
    block_spin]

variable (p q : Ports N l)
abbrev F := RotatedClock.factor (basis N l p) r
abbrev G := (F N l r p).prodCongr (F N l r q)
def pair (d : D N l) := (d p,d q)

theorem direct_power (z : W N l) : (S N l r z).2 p = (F N l r p).symm (z.2 p) := by
  fin_cases r <;> rfl

omit [NeZero N] in
theorem colour_power (d : D N l) : (R N l r d) p = F N l r p (d p) := by
  fin_cases r <;> rfl

omit [NeZero N] in
theorem pair_power (d : D N l) :
    G N l r p q (pair N l p q ((R N l r).symm d)) = pair N l p q d := by
  have e := (R N l r).apply_symm_apply d
  exact Prod.ext ((colour_power N l r p _).symm.trans (congrFun e p))
    ((colour_power N l r q _).symm.trans (congrFun e q))

abbrev C (m : Clock.Multiplier (Value N l p)) (n : Clock.Multiplier (Value N l q)) :=
  RotatedClock.clock m n (basis N l p) (basis N l q) r

omit [NeZero N] in
theorem clock_power (m : Clock.Multiplier (Value N l p)) (n : Clock.Multiplier (Value N l q))
    (d : Value N l p × Value N l q) :
    (G N l r p q).symm (Clock.rho m n d) = (C N l r p q m n).ρ d := by
  have eq (a : Ports N l) (u v : Value N l a) :
      (F N l r a).symm u =
        (Orbit.spin (basis N l a).single.turn r (u,v)).1 := by
    fin_cases r <;> simp [Orbit.spin,RotatedClock.one_turn,F,RotatedClock.factor,
      RotatedClock.unit]
  have h := RotatedClock.rotated m n (basis N l p) (basis N l q) r d
  exact Prod.ext ((eq p _ (Clock.e m d).1).trans (congrArg (fun z => z.1.1) h))
    ((eq q _ (Clock.e m d).2).trans (congrArg (fun z => z.2.1) h))

end
end QuarterTurns.Circuit.Layout.Forward
