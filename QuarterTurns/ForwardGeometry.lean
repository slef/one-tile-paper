import QuarterTurns.ForwardTurn

/-! Recover the core indices and the line parameter from a common
physical target. On a line the opposite coordinate is untouched,
including its high digit. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

section
variable {m : ℕ} [NeZero m]
theorem same_top (r : Fin 4) (x y : Coord m) (b c : Sq m)
    (hx : low _ x = 0) (hy : low _ y = 0)
    (eq : x + (Orbit.spin rot r (Prod.map lift lift b)).1 =
      y + (Orbit.spin rot r (Prod.map lift lift c)).1) : top x = top y := by
  rw [PositionSeed.window_turn,PositionSeed.window_turn,Prod.fst_add,Prod.fst_add,
    ← add_assoc,← add_assoc,add_right_cancel_iff] at eq
  have h := congrArg (low m) eq
  simp [hx,hy,Prod.map] at h
  simp [Prod.map,h] at eq
  rw [eq]

end

variable (r : Fin 4) {x y : W N l} {d e : D N l}
omit [NeZero N] in
theorem active_zero (hx : (x,d) ∈ graph N l) :
    low _ x.1.1.2.1.1 = 0 ∧ low _ x.1.1.2.2.1 = 0 :=
  ⟨congrArg (fun b => b.1.2.1.1) hx.1, congrArg (fun b => b.1.2.2.1) hx.1⟩

omit [NeZero N] in
theorem stored (hx : (x,d) ∈ graph N l) :
    levels N l x = highs N l (pull N l x) :=
  sub_eq_zero.mp (congrArg Prod.snd hx.1)

theorem same_core (hx : (x,d) ∈ graph N l) (hy : (y,e) ∈ graph N l)
    (a b : W N l) (u v : B N l) (ha : a.1.1 = 0) (hb : b.1.1 = 0)
    (eq : x + S N l r (win N l u + a) = y + S N l r (win N l v + b)) :
    (pull N l x).1 = (pull N l y).1 := by
  have h := congrArg (fun z => z.1.1) eq
  simp only [Prod.fst_add,core_power,ha,hb,add_zero,win,Core.window] at h
  have t := congrArg Prod.snd h
  obtain ⟨p,q⟩ := active_zero N l hx
  obtain ⟨u',v'⟩ := active_zero N l hy
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (Prod.ext (same_top r _ _ _ _ p u' (congrArg (fun z => z.1.1) t))
    (same_top r _ _ _ _ q v' (congrArg (fun z => z.2.1) t)))

variable (i : Names N l)
theorem read_iff (z w : W N l) :
    read N l i (S N l r z) = read N l i (S N l r w) ↔ read N l i z = read N l i w := by
  have f (a b : W N l) (h : read N l i a = read N l i b) :
      read N l i (spin N l a) = read N l i (spin N l b) := by
    rw [read_turn,read_turn]; simp only [Layout.x,Layout.y,AddMonoidHom.comp_apply,h]
  have g (a b : W N l) : read N l i (spin N l a) = read N l i (spin N l b) ↔
      read N l i a = read N l i b := by
    refine ⟨fun h => ?_,f a b⟩
    simpa [twice] using f _ _ h
  fin_cases r <;> simp [S,power,Orbit.spin,g]

def opposite {m : ℕ} (a : Bool) (x : Sq m) := if a then x.1 else x.2

theorem untouched (a : Bool) (u : B N l) (hu : (slot N l i a).read u = 0)
    (z : W N l) (v : Letter N l i) (hz : z.1 = (step N l i a v).1) :
    opposite a ((S N l r (win N l u + z)).1.2 (.inr i)) = 0 := by
  have one (w : W N l) (h : opposite a (w.1.2 (.inr i)) = 0) :
      opposite a ((spin N l w).1.2 (.inr i)) = 0 := by
    rw [block_spin]
    have eq := turn_formula (line N l i).double
      (fun z => ((line N l i).raised.i*z.1,-(line N l i).raised.i*z.2))
      (line N l i).raised.diagonal (w.1.2 (.inr i))
    erw [eq]
    cases a <;> simp [opposite] at h ⊢ <;> rw [h,mul_zero]
  have h : opposite a ((win N l u + z).1.2 (.inr i)) = 0 := by
    cases a <;> simp [slot,take] at hu <;>
      simp [opposite,hz,step,inc,place,axis,win,hu,high_zero]
  fin_cases r
  · exact h
  · exact one _ h
  · exact one _ (one _ h)
  · exact one _ (one _ (one _ h))


omit [NeZero N] in
def level (a : Bool) (u : Input N l) :=
  if a then (highs N l u (.inr i)).2 else (highs N l u (.inr i)).1

structure Along (a : Bool) (u v : Input N l) (j k : Letter N l i) : Prop where
  core : u.1 = v.1
  other : ∀ t, t ≠ i → u.2.1 (.inr t) = v.2.1 (.inr t)
  fixed : opposite a (u.2.1 (.inr i)) = opposite a (v.2.1 (.inr i))
  hi : level N l i a u = level N l i a v
  eq : u.2.1 (.inr i) = v.2.1 (.inr i) → j = k

theorem along (hx : (x,d) ∈ graph N l) (hy : (y,e) ∈ graph N l)
    (a : Bool) (u v : B N l) (hu : (slot N l i a).read u = 0)
    (hv : (slot N l i a).read v = 0) (z w : W N l) (j k : Letter N l i)
    (hz : z.1 = (step N l i a j).1) (hw : w.1 = (step N l i a k).1)
    (eq : x + S N l r (win N l u + z) = y + S N l r (win N l v + w)) :
    Along N l i a (pull N l x) (pull N l y) j k := by
  have coord (t : Names N l) :
      read N l t x + read N l t (S N l r (win N l u + z)) =
      read N l t y + read N l t (S N l r (win N l v + w)) := by
    simpa only [map_add (read N l t) x,map_add (read N l t) y] using congrArg (read N l t) eq
  have zero := untouched N l r i a u hu z j hz
  have zero' := untouched N l r i a v hv w k hw
  have op : opposite a (x.1.2 (.inr i)) = opposite a (y.1.2 (.inr i)) := by
    have e := congrArg (fun t => opposite a (t.1.2 (.inr i))) eq
    cases a <;> simp only [opposite,ite_true,Bool.false_eq_true,ite_false] at zero zero' ⊢ <;>
      simpa only [opposite,ite_true,Bool.false_eq_true,ite_false,Prod.fst_add,Prod.snd_add,
        Pi.add_apply,zero,zero',add_zero] using e
  have p (t) : read N l t (win N l u + z) = read N l t (step N l i a j) := by
    rw [map_add,read_win,zero_add]; simp only [read,AddMonoidHom.coe_mk,ZeroHom.coe_mk,hz]
  have q (t) : read N l t (win N l v + w) = read N l t (step N l i a k) := by
    rw [map_add,read_win,zero_add]; simp only [read,AddMonoidHom.coe_mk,ZeroHom.coe_mk,hw]
  refine ⟨same_core N l r hx hy z w u v (by rw [hz]; rfl) (by rw [hw]; rfl) eq,?_,?_,?_,?_⟩
  · intro t ne
    have h := coord t
    have key := (read_iff N l r t (win N l u + z) (win N l v + w)).mpr (by
      rw [p,q,step,step,Layout.apart N l t i ne,Layout.apart N l t i ne])
    rw [key] at h
    exact add_right_cancel h
  · cases a <;> exact congrArg (low _) op
  · unfold level
    rw [← stored N l hx,← stored N l hy]
    cases a <;> exact congrArg top op
  · intro he
    have h := coord i
    change read N l i x = read N l i y at he
    rw [he] at h
    have g := (read_iff N l r i _ _).mp (add_left_cancel h)
    rw [p,q,step_read,step_read] at g
    cases a <;> simp [axis] at g <;> exact g

end
end QuarterTurns.Circuit.Layout.Forward
