import QuarterTurns.CircuitFrame

/-! Address and frame digits on the circuit quotient. Each pair can be
set independently of every other pair. The basic window preserves them. -/
namespace QuarterTurns.Circuit.Layout
open Function Parameters Layers Position Guard
attribute [local instance] Circuit.primeFact
noncomputable section
open scoped Classical

variable (N : ℕ) (l : List Shape) (i j : Names N l)
def read : W N l →+ Sq (length N l i) where
  toFun w := (low _ (w.1.2 (.inr i)).1,low _ (w.1.2 (.inr i)).2)
  map_zero' := by simp
  map_add' _ _ := by simp

def x := (AddMonoidHom.fst _ _).comp (read N l i)
def y := (AddMonoidHom.snd _ _).comp (read N l i)

theorem read_win (b : B N l) : read N l i (win N l b) = 0 := by
  simp [read,win,Prod.ext_iff]

theorem read_pos (a : A N l) (z : Cell) :
    read N l i (pos N l a z) = a.1.2 (.inr i) := by
  simp [read,pos,Prod.map]

theorem same (p : Sq (length N l i * length N l i)) :
    read N l i (inc N l i p) = (low _ p.1,low _ p.2) := by
  simp [read,inc,place]

theorem apart (h : i ≠ j) (p : Sq (length N l j * length N l j)) :
    read N l i (inc N l j p) = 0 := by
  have ne : (Sum.inr i : Blocks N l) ≠ .inr j := by simpa
  simp [read,inc,place,Pi.single_eq_of_ne ne,Prod.ext_iff]

theorem split (h : i ≠ j) : Surjective ((read N l i).prod (read N l j)) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  refine ⟨inc N l i (lift a,lift b) + inc N l j (lift c,lift d),?_⟩
  simp [AddMonoidHom.prod_apply,map_add,same,apart N l i j h,apart N l j i h.symm]

def sum (w : W N l) := x N l i w + y N l i w

variable [NeZero N]
def primary := diagonal (line N l none).raised (inc N l none) (turns N l none)
theorem twice : ∀ z, spin N l (spin N l z) = -z := square_turn (quotient N l) (rotation N l)
def dir := anti (twice N l) (inc N l i)

theorem quiet_frame (w : W N l) : Constant (primary N l) (sum N l none) true w := by
  intro k
  change sum _ _ _ (w - inc N l none (_, _)) = _
  unfold sum x y
  simp only [AddMonoidHom.comp_apply,map_sub,same,AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd,neg_mul,map_neg]
  abel

theorem dirs : (∀ t, ∃ h, x N l i ((dir N l i).dir false h) = t ∧
    y N l i ((dir N l i).dir false h) = -t) ∧
    ∀ h, x N l i ((dir N l i).dir false h) + y N l i ((dir N l i).dir false h) = 0 :=
  anti_dirs (x N l i) (y N l i) (twice N l) (inc N l i)
    (fun z => congrArg Prod.fst (same N l i z)) (fun z => congrArg Prod.snd (same N l i z))

theorem affine {Y : Type} {a : W N l → Y} {T U S : W N l → ZMod (length N l i)}
    (ne : none ≠ i) (ha : Factors (read N l none) a)
    (live : ∃ w, ¬Constant (primary N l) a false w)
    (ht : Factors (x N l i) T) (hu : Factors (y N l i) U)
    (hs : ∀ w, T w + U w = S w) (pair : Guard.Pair (primary N l) (dir N l i) a S)
    (varies : Frame.Active U) :
    ∃ c t u : ZMod (length N l i), c ≠ 0 ∧
      ∀ w, T w = c*x N l i w + t ∧ U w = c*y N l i w + u :=
  address (x N l i) (y N l i) (primary N l) (dir N l i)
    (split N l none i ne) ha live (dirs N l i).1 ht hu hs pair varies

theorem canonical (ne : none ≠ i) :
    Guard.Pair (primary N l) (dir N l i) (sum N l none) (sum N l i) := by
  refine address_forward (x N l i) (y N l i) (primary N l) (dir N l i)
    (quiet_frame N l) ?_ ?_ (dirs N l i).2
  · intro b w k
    cases b <;> simp [dir,anti,lines,turns,sum,x,y,apart N l none i ne]
  · intro b k
    cases b <;> simp [primary,diagonal,x,y,apart N l i none ne.symm]

theorem live_frame : ∃ w, ¬ Constant (primary N l) (sum N l none) false w := by
  refine ⟨0,fun h => ?_⟩
  have he := h 1
  simp [primary,diagonal,sum,x,y,same] at he
  have bad : (2 : ZMod (length N l none)) = 0 := by
    rw [one_add_one_eq_two.symm]
    exact neg_eq_zero.mp (by rw [neg_add]; exact he)
  have := (line N l none).two
  rw [bad,zero_mul] at this
  exact zero_ne_one this

theorem read_turn (w : W N l) :
    read N l i (spin N l w) =
      (low _ (line N l i).raised.i * x N l i w,-low _ (line N l i).raised.i * y N l i w) := by
  have e : (spin N l w).1.2 (.inr i) =
      (piece N l (.inr i)).turn (w.1.2 (.inr i)) := by
    change ((inputs N l).turn w.1).2 (.inr i) = _
    rw [inputs,Layer.join_turn]
    exact Layer.aux_turn _ _ _ _ _
  have f := turn_formula (line N l i).double
    (fun z => ((line N l i).raised.i*z.1,-(line N l i).raised.i*z.2))
    (line N l i).raised.diagonal (w.1.2 (.inr i))
  have g := e.trans f
  simp [x,y,read,g]

theorem x_closed (w : W N l) (h : x N l i w = 0) : x N l i (spin N l w) = 0 := by
  change (read N l i _).1 = 0
  rw [read_turn,h,mul_zero]

theorem y_closed (w : W N l) (h : y N l i w = 0) : y N l i (spin N l w) = 0 := by
  change (read N l i _).2 = 0
  rw [read_turn,h,mul_zero]

theorem read_closed (w : W N l) (h : read N l i w = 0) :
    read N l i (spin N l w) = 0 :=
  Prod.ext (x_closed N l i w (congrArg Prod.fst h)) (y_closed N l i w (congrArg Prod.snd h))

end
end QuarterTurns.Circuit.Layout
