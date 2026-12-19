import QuarterTurns.VertexDecode

/-! The frame, address, comparison, and vertex constraints all have
concrete tests. Additional tests can restrict the two position seeds. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Bundle Copies Book
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
    {H C : Type} (extra : H → Finset (W N l × D N l))
    (rule : C → Rule (spin N l) (reply N l)) (v : C → Var N l (Option Keys))
    (target : ∀ g, lab N l (Labels N l) (v g)) (req : Request N l)

def additional : Request N l := fun a d => locks N l a d ∧ req a d

def System := Wired N l (Values N) (legal N l) extra rule v target (additional N l req)

theorem read (h : System N l extra rule v target req) :
    ∃ b, Delivery N l (Values N) (legal N l) (additional N l req) b ∧ Decoded N l b := by
  obtain ⟨b,hb⟩ := deliver N l (Values N) (legal N l) extra rule v target (additional N l req) h
  refine ⟨b,hb,read_vertices N l b ?_⟩
  obtain ⟨r,h1,h2,h3,h4,a,d,loc,tests,live,dep,hr⟩ := hb
  exact ⟨r,h1,h2,h3,h4,a,d,loc,tests.1,live,dep,hr⟩

theorem compile [Finite H] [Finite C] (make : Implemented N l (Labels N l) req)
    (valid : ∀ h, (extra h).Nonempty) :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ System N l extra rule v target req) ∧
      (Tiles shape → ∃ b, Delivery N l (Values N) (legal N l) (additional N l req) b ∧
        Decoded N l b) := by
  have impl : Implemented N l (Labels N l) (additional N l req) := by
    intro f
    obtain ⟨c⟩ := implement N l f
    obtain ⟨e⟩ := make f
    exact ⟨c.both e⟩
  obtain ⟨shape,ne,sym,e,_⟩ :=
    compile_wires N l (Values N) (legal N l) extra rule v target (additional N l req) impl valid
  exact ⟨shape,ne,sym,e,fun h => read N l extra rule v target req (e.mp h)⟩

/-- This instance omits all position tests. Its reverse implication
isolates the selector and run conditions on the decoded wires. -/
def Skeleton :=
  Wired N l (Values N) (legal N l) (fun u : Empty => u.elim)
    (fun u : Empty => u.elim) (fun u : Empty => u.elim)
    (fun u : Empty => u.elim) (locks N l)

theorem skeleton (big : 6 ≤ N) (div : 3 ∣ N) :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ Skeleton N l) ∧
      (Tiles shape → ∃ b, Delivery N l (Values N) (legal N l) (locks N l) b ∧
        Decoded N l b ∧ (Checked N l b → Problem (N,l))) := by
  obtain ⟨shape,ne,sym,e,delivery⟩ :=
    compile_wires N l (Values N) (legal N l) (fun u : Empty => u.elim)
      (fun u : Empty => u.elim) (fun u : Empty => u.elim) (fun u : Empty => u.elim)
      (locks N l) (implement N l) (fun u => u.elim)
  refine ⟨shape,ne,sym,e,fun h => ?_⟩
  obtain ⟨b,hb⟩ := delivery h
  have d := read_vertices N l b hb
  exact ⟨b,hb,d,fun checks => decode N l b (d.signals checks) big div⟩

end
end QuarterTurns.Circuit.Layout.VertexTests
