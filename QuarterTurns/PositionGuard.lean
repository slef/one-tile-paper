import QuarterTurns.FrameTransfer

/-! Guard every position channel against the high dummy digit.
Using every value of one address variable makes the guard apply
at every address in the selected frame. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Position Guard Channel Lift Bundle Copies Book
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

def pick : Book.Axis N l := .inl .common
abbrev Tag := Letter N l (some (pick N l))
abbrev GIndex := (Bool × Bool) × Tag N l

def request (g : GIndex N l) : Request N l :=
  Guard.seedRequest (L := lab N l (Labels N l)) (primary N l)
    (Guard.dummy (Pos.dummy N l g.1.1) (twice N l)) (Pos.seed N l g.1.1 g.1.2).colour
    (.inl none) (.inl (some (pick N l))) g.2

def quiet : Request N l := fun a d => ∀ g, request N l g a d

theorem implement_quiet : Implemented N l (Labels N l) (quiet N l) := by
  intro f
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  refine ⟨Constraint.all (req := request N l) (fun g => ?_)⟩
  exact Guard.seedConstraint f inj rot (primary N l)
    (Guard.dummy (Pos.dummy N l g.1.1) (twice N l)) (Pos.seed N l g.1.1 g.1.2).colour
    (.inl none) (.inl (some (pick N l))) g.2 (by simp) (Pos.seed N l g.1.1 g.1.2).onto

def Active (d : W N l → D N l) :=
  ∀ (s j : Bool) (z : W N l), ∃ v, Frame.Active (fun u : Digit (Pos.alphabet N l s j) =>
    Pos.out N l s j (d (z - Pos.line N l s v - (Pos.seed N l s j).key (lift u))))

theorem active {M : Set (W N l × D N l)} (base : Exact M (offsets (win N l) 0))
    (pass : ∀ g r, Exact M (fun z : ↥(Pos.tests N l g) =>
      Orbit.spin (Prod.map (spin N l) (reply N l)) r z.val))
    (a : W N l → Data N l) (q : quiet N l a (output base))
    (live : Live N l (Labels N l) a)
    (dep : Factors (Layout.read N l none) (fun w => F N l (Labels N l) (a w))) :
    Active N l (output base) := by
  intro s j
  apply Pos.activity N l s j base pass
  intro z
  exact enabled N l (Guard.dummy (Pos.dummy N l s) (twice N l)) dep live
    (q ((s,j),U N l (Labels N l) (a z) (pick N l))) z rfl

def firing (req : Request N l) : Request N l :=
  fun a d => req a d ∧ Active N l d

/-- Strengthen the existing witness in place so the activity comes
from the same cover, orientation, and addresses as the decoded wires. -/
theorem augment {C : Type} (rule : C → Rule (spin N l) (reply N l))
    (v : C → Var N l (Option Keys)) (target : ∀ g, lab N l (Labels N l) (v g))
    (req : Request N l) (includes : ∀ a d, req a d → quiet N l a d)
    (h : System N l (Pos.tests N l) rule v target req) :
    System N l (Pos.tests N l) rule v target (firing N l req) := by
  obtain ⟨M,base,a,tests,points,limits,⟨need,live,aff⟩,bars⟩ := h
  let label := fun w => a (origin base w)
  have old : Book.together N l (Values N) (additional N l req) label
      (output base) := need none
  have act := active N l base (fun g => tests (.inr (.inr g))) label (includes _ _ old.2.2) live
    (need (some (.inl ())))
  refine ⟨M,base,a,tests,points,limits,⟨?_,live,aff⟩,bars⟩
  rintro (_|g)
  · exact ⟨old.1,old.2.1,old.2.2,act⟩
  · exact need (some g)

def Positions :=
  System N l (Pos.tests N l) (fun u : Empty => u.elim) (fun u : Empty => u.elim)
    (fun u : Empty => u.elim) (quiet N l)

theorem positions (big : 6 ≤ N) (div : 3 ∣ N) :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ Positions N l) ∧
      (Tiles shape → ∃ b, Delivery N l (Values N) (legal N l)
        (additional N l (firing N l (quiet N l))) b ∧
        Decoded N l b ∧ (Checked N l b → Problem (N,l))) := by
  obtain ⟨shape,ne,sym,e,_⟩ := compile N l (Pos.tests N l) (fun u : Empty => u.elim)
    (fun u : Empty => u.elim) (fun u : Empty => u.elim) _ (implement_quiet N l) (Pos.valid N l)
  refine ⟨shape,ne,sym,e,fun h => ?_⟩
  have enhanced := augment N l _ _ _ _ (fun _ _ q => q) (e.mp h)
  obtain ⟨b,hb,d⟩ := VertexTests.read N l _ _ _ _ _ enhanced
  exact ⟨b,hb,d,fun checks => decode N l b (d.signals checks) big div⟩

end
end QuarterTurns.Circuit.Layout.VertexTests
