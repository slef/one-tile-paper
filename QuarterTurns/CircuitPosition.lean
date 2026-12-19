import QuarterTurns.PositionActivity
import QuarterTurns.CircuitSeed

/-! Drop the dummy window and the high output over the companion
digit, leaving the high digit over the active private input free. -/
namespace QuarterTurns.Circuit.Layout.Pos
open Function Parameters Layers Position
attribute [local instance] Circuit.primeFact
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) (side : Bool) (j : Private)
abbrev period := prime N (if side then 9 else 2)
abbrev width := Size N l (.inl j)
abbrev Missing := Digit (period N side) × Digit (width N l j)

def dummy : ∀ b, Coord (period N b) →+ W N l
  | false => (expand N l).comp (Core.firstDummy N (P N) (Q N))
  | true => (expand N l).comp (Core.secondDummy N (P N) (Q N))

def line : ∀ b, Digit (period N b) → W N l
  | false,u => expand N l (0,(high u,0),0)
  | true,u => expand N l (0,0,(high u,0))

def key : Coord (width N l j) →+ W N l where
  toFun x := place N l (.inl j) (x,0)
  map_zero' := map_zero (place N l (.inl j))
  map_add' _ _ := by rw [← map_add]; simp

def see : ∀ b, Core.Windows (P N) (Q N) →+ Digit (period N b)
  | false => (AddMonoidHom.snd _ _).comp
      ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
  | true => (AddMonoidHom.snd _ _).comp
      ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))

def insert : ∀ b, Digit (period N b) → Core.Windows (P N) (Q N)
  | false,u => (0,(0,u),0)
  | true,u => (0,0,(0,u))

def get : B N l →+ Missing N l side j where
  toFun b := (see N side b.1,(b.2 (.inl j)).1)
  map_zero' := by simp
  map_add' _ _ := by simp

def put : Missing N l side j →+ B N l where
  toFun u := (insert N side u.1,Pi.single (M := fun a => Sq (Size N l a)) (.inl j) (u.2,0))
  map_zero' := by
    refine Prod.ext ?_ (Pi.single_zero _)
    cases side <;> rfl
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · cases side <;> simp [insert]
    · funext i
      by_cases h : i = .inl j
      · subst i; simp
      · simp [Pi.single_eq_of_ne h]

def move (u : Missing N l side j) : W N l :=
  dummy N l side (lift u.1) + place N l (.inl j) (0,high u.2)

theorem core_add (b : Core.Windows (P N) (Q N)) (h : see N side b = 0)
    (v : Digit (period N side)) :
    Core.window N (b + insert N side v) =
      Core.window N b + (dummy N l side (lift v)).1.1 := by
  rcases b with ⟨_,⟨a,b⟩,c,d⟩
  cases side
  · change b = 0 at h
    subst b
    simp [Core.window,insert,dummy,expand,Core.firstDummy,lift]
  · change d = 0 at h
    subst d
    simp [Core.window,insert,dummy,expand,Core.secondDummy,lift]

def slot : WindowTest.Slot (win N l) (Missing N l side j) where
  read := get N l side j
  put := put N l side j
  move := move N l side j
  back u := by
    refine Prod.ext ?_ ?_
    · cases side <;> rfl
    · simp [get,put]
  zero := by
    have e : ((0,high (0 : Digit (width N l j))) : SquareAt N l (.inl j)) = 0 := by
      simp [high,Prod.ext_iff]
    simp [move,e,lift]
  add b h v := by
    have hz : see N side b.1 = 0 := congrArg Prod.fst h
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change Core.window N (b.1 + insert N side v.1) = Core.window N b.1 +
        ((dummy N l side (lift v.1)).1.1 + 0)
      rw [add_zero,core_add N l side _ hz]
    · have dd : (dummy N l side (lift v.1)).1.2 = 0 := by cases side <;> rfl
      funext i
      by_cases e : i = .inl j
      · subst i; simp [win,move,put,place,dd,high_add,Layout.high_zero]
      · simp [win,move,put,place,dd,Pi.single_eq_of_ne e]
    · have dd : (dummy N l side (lift v.1)).2 = 0 := by cases side <;> rfl
      simp [win,move,dd,place]

theorem sliding : Guard.Sliding (dummy N l side) (win N l) := by
  cases side
  · exact first_slide N l
  · exact second_slide N l

end
end QuarterTurns.Circuit.Layout.Pos
