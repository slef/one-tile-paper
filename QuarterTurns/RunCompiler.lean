import QuarterTurns.RunDecode

/-! The full reverse implication. A single tile enforces the finite
test system, and any solution of the system solves the circuit. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Bundle Copies Book
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

def Full :=
  System N l (Pos.tests N l) (fun u : Empty => u.elim) (fun u : Empty => u.elim)
    (fun u : Empty => u.elim) (requirements N l)

theorem implemented : Implemented N l (Labels N l) (requirements N l) := by
  intro f
  obtain ⟨q⟩ := implement_quiet N l f
  obtain ⟨s⟩ := implement_selectors N l f
  obtain ⟨r⟩ := implement_runs N l f
  exact ⟨(q.both s).both r⟩

theorem sound (big : 6 ≤ N) (div : 3 ∣ N) (h : Full N l) : Problem (N,l) := by
  have enhanced := augment N l _ _ _ (requirements N l) (fun _ _ q => q.1.1) h
  obtain ⟨b,hb,d⟩ := VertexTests.read N l _ _ _ _ _ enhanced
  exact decode N l b (d.signals (recover_checks N l hb d)) big div

theorem compile_full (big : 6 ≤ N) (div : 3 ∣ N) :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ Full N l) ∧ (Tiles shape → Problem (N,l)) := by
  obtain ⟨shape,ne,sym,e,_⟩ := compile N l (Pos.tests N l) (fun u : Empty => u.elim)
    (fun u : Empty => u.elim) (fun u : Empty => u.elim) _ (implemented N l) (Pos.valid N l)
  exact ⟨shape,ne,sym,e,fun h => sound N l big div (e.mp h)⟩

end
end QuarterTurns.Circuit.Layout.VertexTests
