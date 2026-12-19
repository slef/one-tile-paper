import QuarterTurns.ForwardTransverse

/-! All position tests, and both directions of the circuit compiler. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
open PositionSeed
variable (s j : Bool)
variable (r : Fin 4)
abbrev localClock := C N l r (Pos.left N l s j) (Pos.right N l s j)
    (Pos.seed N l s j).left (Pos.seed N l s j).right

theorem plot_test (E : Pattern N l s) (a : Other N l s j) :
    Exact (plot N l s E j a) (PositionSeed.offsets (localClock N l s j r) r) := by
  cases j <;> exact PositionSeed.equation _ _ _ _ _ _

theorem position_pass : good N l (Pos.tests N l ⟨(s,j),none⟩) := by
  let c := Pos.seed N l s j
  apply (Pos.slot N l s (Pos.priv s j)).turns c.colour.read (posOffset N l s j)
    _ _ _ (by simp [Fintype.card_prod]) (basic N l _)
      ((quotient N l).input_stable (off N l) (rotation N l) (stable N l)).2
  intro r a b u v x y d e hu hv hx hy eq out
  have chosen_eq := choose_same N l s j r hx hy u v a b eq
  have clock_eq := port_in N l r (Pos.left N l s (!j)) eq
    ((other_clock N l s j u a).trans (other_clock N l s j v b).symm)
  have he := on_plot N l s j hy
  rw [← chosen_eq,← clock_eq] at he
  let off := PositionSeed.offsets (p := Period N s) (r := Width N l s j) (localClock N l s j r) r
  have same : physical N l s j x d + off (params N l s j u a) =
      physical N l s j y e + off (params N l s j v b) := by
    refine Prod.ext (clock_in N l r _ _ c.left c.right (a := a.1) (b := b.1)
      eq (notes N l s j u a) (notes N l s j v b)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · have h := congrArg (square N l s) eq
      have add (z w : W N l) : square N l s (z+w) = square N l s z + square N l s w :=
        by cases s <;> rfl
      rw [add,add] at h
      change square N l s x + square N l s (S N l r (point N l s j u a)) =
        square N l s y + square N l s (S N l r (point N l s j v b)) at h
      rw [square_offset N l s j r u a hu,square_offset N l s j r v b hv] at h
      exact h
    · have h := clock_out N l r (Pos.left N l s j) (Pos.right N l s j)
        c.left c.right (a := a.1) (b := b.1) (d := d) (e := e) out
      rw [add_comm,add_comm _ (pair N l _ _ e)] at h
      exact h
    · have h := congrArg (fun z => z.1.2 (.inl (Pos.priv s j))) eq
      change x.1.2 _ + (S N l r (point N l s j u a)).1.2 (.inl (Pos.priv s j)) =
        y.1.2 _ + (S N l r (point N l s j v b)).1.2 (.inl (Pos.priv s j)) at h
      rw [private_offset N l s j r u a hu,private_offset N l s j r v b hv] at h
      exact h
  apply recover N l s j (u := u) (v := v)
  apply (plot_test N l s j r (chosen N l s (pull N l x)) (x.2 (Pos.left N l s (!j)))
    (physical N l s j x d + off (params N l s j u a))).unique
  · change physical N l s j x d + off _ - off _ ∈ _
    rw [add_sub_cancel_right]
    exact on_plot N l s j hx
  · rw [same]
    change physical N l s j y e + off _ - off _ ∈ _
    rw [add_sub_cancel_right]
    exact he

theorem complete (h : Problem (N,l)) : Full N l :=
  complete_of_batches N l ⟨control_pass N l,comparison_pass N l,position_pass N l⟩ h

theorem equivalence (big : 6 ≤ N) (div : 3 ∣ N) : Full N l ↔ Problem (N,l) :=
  ⟨sound N l big div,complete N l⟩

theorem compile_circuit (big : 6 ≤ N) (div : 3 ∣ N) :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ Problem (N,l)) := by
  obtain ⟨shape,ne,sym,e,_⟩ := compile_full N l big div
  exact ⟨shape,ne,sym,e.trans (equivalence N l big div)⟩

end
end QuarterTurns.Circuit.Layout.Forward
