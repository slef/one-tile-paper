import QuarterTurns.ForwardShift

/-! Any two placements with a common target use the same recipe.
The position test leaves the transverse index and address unchanged. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
open PositionSeed
variable (s j : Bool)

def across : ∀ s, B N l → Sq (Period N (!s))
  | false,u => u.1.2.2
  | true,u => u.1.2.1

theorem transverse (u : B N l) (a : DirParam N l s j) :
    square N l (!s) (point N l s j u a) = Prod.map lift lift (across N l s u) := by
  cases s <;> simp only [Bool.not] <;> simp [square,point,win,Core.window,posOffset,PositionActivity.Seed.batch,Pos.seed,
    Pos.key,place,Pos.line,Pos.dummy,expand,Core.firstDummy,Core.secondDummy,inject,across]

theorem period_fixed (u : B N l) (a : DirParam N l s j) : (point N l s j u a).1.1.1 = 0 := by
  cases s <;> simp [point,win,Core.window,posOffset,PositionActivity.Seed.batch,Pos.seed,
    Pos.key,place,Pos.line,Pos.dummy,expand,Core.firstDummy,Core.secondDummy,inject]

theorem no_address (u : B N l) (a : DirParam N l s j) (i : Names N l) :
    read N l i (point N l s j u a) = 0 := by
  rw [point,map_add,read_win,zero_add]
  cases s <;> simp [posOffset,PositionActivity.Seed.batch,Pos.seed,
    Pos.key,place,Pos.line,Pos.dummy,expand,inject,read,Prod.ext_iff]

omit [NeZero N] in
theorem plan_transverse (z t : XY N) (v : Book.Vertex N l) (p : z.1 = t.1)
    (h : side N (!s) z = side N (!s) t) : planAt N l s v z = planAt N l s v t := by
  unfold planAt
  congr 1
  cases s <;> cases v <;> simp [chooseMode] <;> rename_i b <;>
    cases b <;> simp only [Bool.not,side] at h <;> simp [signal,p,h] <;> rfl

theorem choose_same (r : Fin 4) {x y : W N l} {d e : D N l}
    (hx : (x,d) ∈ graph N l) (hy : (y,e) ∈ graph N l)
    (u v : B N l) (a b : DirParam N l s j)
    (eq : x + S N l r (point N l s j u a) = y + S N l r (point N l s j v b)) :
    chosen N l s (pull N l x) = chosen N l s (pull N l y) := by
  have addr : addressOf N l (pull N l x) = addressOf N l (pull N l y) := by
    funext i
    have q := congrArg (read N l (some i)) eq
    rw [map_add _ x,map_add _ y,(read_iff N l r (some i) _ _).mpr
      ((no_address N l s j u a _).trans (no_address N l s j v b _).symm)] at q
    exact congrArg Prod.fst (add_right_cancel q)
  unfold chosen
  rw [addr]
  apply plan_transverse
  · have h := congrArg (fun z => z.1.1.1) eq
    change x.1.1.1 + (S N l r (point N l s j u a)).1.1.1 =
      y.1.1.1 + (S N l r (point N l s j v b)).1.1.1 at h
    rw [core_power,core_power,period_fixed,period_fixed] at h
    exact add_right_cancel h
  · have h := congrArg (square N l (!s)) eq
    have add (z w : W N l) : square N l (!s) (z+w) = square N l (!s) z + square N l (!s) w :=
      by cases s <;> rfl
    rw [add,add,projection,projection,transverse,transverse] at h
    have zero {w : W N l} {f : D N l} (hw : (w,f) ∈ graph N l) :
        low _ (square N l (!s) w).1 = 0 := by
      cases s
      · exact (active_zero N l hw).2
      · exact (active_zero N l hw).1
    have g := same_top r _ _ _ _ (zero hx) (zero hy) (congrArg Prod.fst h)
    cases s <;> exact g

end
end QuarterTurns.Circuit.Layout.Forward
