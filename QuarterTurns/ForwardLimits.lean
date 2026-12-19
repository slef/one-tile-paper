import QuarterTurns.ForwardLocal

/-! The two controls and the comparison seed satisfy their unconditional
permission rules at every window, including windows off the bar planes. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

theorem read_control (i : Names N l) (j : Bool) (u : Input N l) :
    (control N l i j).colour.read (assemble N l u).colour = (controlView N l i j u).2.1 :=
  Prod.ext (output_eq N l u (.inr (.inl (i,j,0)))) (output_eq N l u (.inr (.inl (i,j,1))))

theorem read_comparison (i : Book.Axis N l) (u : Input N l) :
    (comparator N l i).colour.read (assemble N l u).colour = (compareView N l i u).2.1 :=
  Prod.ext (output_eq N l u (.inr (.inr (i,0)))) (output_eq N l u (.inr (.inr (i,1))))

omit [NeZero N] in
theorem pull_inject (p : Ports N l) (w : W N l) (k : Value N l p) :
    pull N l (w - inject N l p k) =
      ((pull N l w).1,(pull N l w).2.1,w.2 - pin N l p k) := by
  simp [pull,inject]

omit [NeZero N] in
theorem table_fixed (i : Names N l) (j : Bool) (u : Input N l)
    (k : ControlKey N l i j) :
    controlTable N l i (u.1,u.2.1,u.2.2 - pin N l (privatePort N l i j) k) j =
    controlTable N l i u j := by
  have ne (r : Bool) : firstPort N l i r ≠ privatePort N l i j := by
    cases r <;> cases j <;> simp [firstPort,privatePort]
  cases j <;> simp [controlTable,clockAt,pin,Pi.single_eq_of_ne (ne _)]

theorem controls : Controls N l (body N l) (assemble N l) := by
  intro i j w
  let u := pull N l w
  let t := controlTable N l i u j
  let k := privatePort N l i j
  have value (a : ControlKey N l i j) :
      (control N l i j).colour.read (colours N l (assemble N l)
        (w - (control N l i j).key a)) = t.tag (coordAt N l i u) (w.2 k - a) := by
    unfold colours
    rw [read_control]
    change (controlView N l i j (pull N l (w - inject N l k a))).2.1 = _
    rw [pull_inject]
    change (controlTable N l i (u.1,u.2.1,u.2.2 - pin N l (privatePort N l i j) a) j).tag
      (coordAt N l i u) (w.2 k - pin N l k a k) = _
    rw [table_fixed N l i j u a]
    rw [pin,Pi.single_eq_same]
  rintro ⟨a,b,diff⟩
  simp only [value] at diff
  have h := (control_active N l i j u).mp ⟨_,_,diff⟩
  cases i <;> exact h

theorem comparisons : Comparisons N l (body N l) (assemble N l) := by
  intro i w
  let u := pull N l w
  let t := compareTable N l i u
  let k := digitPort N l i
  have value (a : Digit (Book.Private N l i)) :
      (comparator N l i).colour.read (colours N l (assemble N l)
        (w - (comparator N l i).key a)) = t.tag (addressOf N l u i) (w.2 k - a) := by
    unfold colours
    rw [read_comparison]
    change (compareView N l i (pull N l (w - inject N l k a))).2.1 = _
    rw [pull_inject]
    change t.tag (addressOf N l u i) (w.2 k - pin N l k a k) = _
    rw [pin,Pi.single_eq_same]
  rintro ⟨a,b,diff⟩
  simp only [value] at diff
  exact compare_active N l i u ⟨_,_,diff⟩

end
end QuarterTurns.Circuit.Layout.Forward
