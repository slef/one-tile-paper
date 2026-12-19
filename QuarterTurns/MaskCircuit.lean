import QuarterTurns.MaskTrace
import QuarterTurns.MaskModel

/-! Specialization of the quotient certificate to the single-tile
circuit. All data needed for the forward witness exist unconditionally,
even for an input that has no respecting bar tiling. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
open Bundle Copies

theorem implements : Implemented N l (VertexTests.Labels N l) (demand N l) := by
  apply Book.implemented
  apply Book.implement
  intro f
  obtain ⟨c⟩ := VertexTests.implement N l f
  obtain ⟨r⟩ := VertexTests.implemented N l f
  exact ⟨c.both r⟩

theorem certified : Nonempty (Mask.Model (N,l)) := by
  let _ : Nonempty (Var N l (Option Keys)) := ⟨.inl none⟩
  let _ : Nontrivial (W N l) := by
    let x : W N l := (((0,(lift (1 : ZMod (P N)),0),0),0),0)
    refine ⟨0,x,fun e => ?_⟩
    have he := congrArg (fun w : W N l => low (P N) w.1.1.2.1.1) e
    simp [x] at he
  have _ : Finite (Book.Family N l) := inferInstance
  have _ : Finite (Book.Tests N l) := inferInstance
  have _ : Finite (Pos.Index N l) := inferInstance
  have _ : Finite (Limits N l) := inferInstance
  have _ : Finite (Denied N l) := inferInstance
  have ready := Prepared.ready N l (prepare N l
    ⟨control_pass N l,comparison_pass N l,position_pass N l⟩)
  refine Copies.model (quotient N l) (win N l) (accept N l) (tests N l)
    (limits N l) (varAt N l) (deniedAt N l) (pos N l)
    (off N l) (rotation N l) (loc N l) (line N l none).raised (inc N l none)
    (turns N l none) (.inl none) ?_ ?_ (stable N l) (implements N l) ready ?_
  · exact forced N l (VertexTests.Labels N l) (accept N l)
      (Sum.elim (compareTests N l) (Pos.tests N l))
      (Sum.elim (Book.forbid N l) (fun u : Empty => u.elim))
      (Sum.elim (indexOf N l) (fun u : Empty => u.elim))
      (expected N l (Values N) (fun u : Empty => u.elim) (fun u => u.elim))
  · rintro (⟨i,g⟩|g|g)
    · exact Layout.valid N l i g
    · exact Book.compare_valid N l g
    · exact Pos.valid N l g
  · intro G I J K _ M E h
    exact traced_decodes N l M E (trace_read N l M E h)

end
end QuarterTurns.Circuit.Layout.Forward
