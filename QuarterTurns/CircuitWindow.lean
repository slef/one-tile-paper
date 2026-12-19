import QuarterTurns.AuxActivity
import QuarterTurns.CircuitRead

/-! The two possible auxiliary line tests. The monitored output is
the high digit lying over the *other* low coordinate. -/
namespace QuarterTurns.Circuit.Layout
open Function Parameters Layers Position WindowTest
attribute [local instance] Circuit.primeFact
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) (i : Names N l) (rev : Bool)

def axis {r : ℕ} (u : ZMod r) : Sq r := if rev then (0,u) else (u,0)

def take : B N l →+ ZMod (length N l i) where
  toFun b := if rev then (b.2 (.inr i)).2 else (b.2 (.inr i)).1
  map_zero' := by cases rev <;> rfl
  map_add' _ _ := by cases rev <;> rfl

def put : ZMod (length N l i) →+ B N l where
  toFun u := (0,Pi.single (M := fun j => Sq (Size N l j)) (.inr i) (axis rev u))
  map_zero' := by cases rev <;> simp [axis,show ((0,0) : Sq (length N l i)) = 0 by rfl]
  map_add' x y := by
    refine Prod.ext (zero_add _).symm ?_
    funext j
    by_cases h : j = .inr i
    · subst j; cases rev <;> simp [axis]
    · simp [Pi.single_eq_of_ne h]

@[local simp] theorem high_zero {r : ℕ} [NeZero r] : high (0 : ZMod r) = 0 := by simp [high]

def rise : ZMod (length N l i) →+ W N l where
  toFun u := inc N l i (axis (!rev) (high u))
  map_zero' := by
    cases rev <;> simp [axis,show ((0,0) : SquareAt N l (.inr i)) = 0 by rfl]
  map_add' x y := by
    rw [← map_add]
    cases rev <;> simp [axis,high_add]

def slot : WindowTest.Slot (win N l) (ZMod (length N l i)) where
  read := take N l i rev
  put := put N l i rev
  move := rise N l i rev
  zero := map_zero _
  back u := by cases rev <;> simp [take,put,axis]
  add b _ v := by
    refine Prod.ext (Prod.ext ?_ ?_) (zero_add _).symm
    · change Core.window N (b.1 + 0) = Core.window N b.1 + 0
      rw [add_zero,add_zero]
    · funext j
      by_cases h : j = .inr i
      · subst j; cases rev <;> simp [win,put,rise,inc,place,axis,high_add]
      · simp [win,put,rise,inc,place,Pi.single_eq_of_ne h]

def step (v : ZMod (length N l i)) := inc N l i (axis rev (lift v))

theorem step_read (v : ZMod (length N l i)) :
    read N l i (step N l i rev v) = axis rev v := by
  rw [step,same]
  cases rev <;> simp [axis]

end
end QuarterTurns.Circuit.Layout
