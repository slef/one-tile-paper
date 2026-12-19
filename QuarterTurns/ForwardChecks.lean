import QuarterTurns.ForwardAuxTest

/-! All control and comparison batches of the circuit. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

def ctrl (i : Names N l) (j : Bool) : Auxiliary N l i i.isSome
    (firstPort N l i j) (secondPort N l i j) (privatePort N l i j) where
  table u := controlTable N l i u j
  pos := coordAt N l i
  valid := control_valid N l i j
  equal := by
    intro u v _ _ _ h
    have e := h (firstPort N l i (!j)) (by cases j <;> simp [firstPort])
      (by cases j <;> simp [firstPort,secondPort]) (by cases j <;> simp [firstPort,privatePort])
    cases j <;> simp only [controlTable,clockAt] <;> erw [e] <;> rfl
  unique := by
    intro u v a b h e
    apply h.eq
    have f := h.fixed
    cases i
    · change (u.2.1 (.inr none)).2 = (v.2.1 (.inr none)).2 at f
      simp only [coordAt,Option.isSome_none,Bool.false_eq_true,ite_false,f,add_left_inj] at e
      exact Prod.ext e f
    · exact Prod.ext f e
  values := by
    intro u
    refine Prod.ext ?_ (Prod.ext (read_control N l i j u) (output_eq N l u (.inr (.inl (i,j,2)))))
    have e : level N l i i.isSome u = (controlView N l i false u).1 := by cases i <;> rfl
    cases j
    · exact e
    · exact e.trans (common N l i u)

def cmp (i : Book.Axis N l) : Auxiliary N l (some i) false
    (smallPort N l i) (bigPort N l i) (digitPort N l i) where
  table := compareTable N l i
  pos u := addressOf N l u i
  valid := compare_valid N l i
  equal := by
    intro u v _ _ h _
    unfold compareTable
    rw [h.core]
    apply Address.Links.channel_same
    intro j ne
    exact congrArg Prod.fst (h.other (some j) (by simpa))
  unique := fun h e => h.eq (Prod.ext e h.fixed)
  values := fun u => Prod.ext rfl (Prod.ext (read_comparison N l i u)
    (output_eq N l u (.inr (.inr (i,2)))))

theorem control_pass (i : Names N l) (j : Bool) : good N l (test N l i ⟨j,none⟩) := by
  unfold test control
  exact aux_test N l i _ _ _ _ _ _ _ _ _ (ctrl N l i j)

theorem comparison_pass (i : Book.Axis N l) : good N l (compareTests N l ⟨i,none⟩) := by
  unfold compareTests comparator
  exact aux_test N l (some i) _ _ _ _ _ _ _ _ _ (cmp N l i)

end
end QuarterTurns.Circuit.Layout.Forward
