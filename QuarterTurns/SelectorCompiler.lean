import QuarterTurns.SelectorGuard

/-! A periodic selector bit that occurs somewhere has a witness
supported on a single residue. Its respecting plane uses vertical
bars. This leaves only the two families of run tests on each axis. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Bundle Copies Book
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

def Probes {p : ℕ} (q : ℕ) (u : Answers N p) :=
  (∀ h, Probe.Test q (u (.inr (.inl h)))) ∧
  (∀ h, Probe.Test q (u (.inr (.inr h))))

theorem check_of_hits {p q : ℕ} {u : Answers N p}
    (periodic : PeriodicSelectors N u) (seen : ∀ h, ∃ i, u (.inl h) i)
    (runs : Probes N q u) : Check q u := by
  refine ⟨?_,runs⟩
  intro h
  obtain ⟨i,hi⟩ := seen h
  let f (z : ZMod p) (k : Bool) := if z = i then k else false
  refine ⟨Bool,Bool,f,⟨i,false,true,by simp [f]⟩,?_,?_⟩
  · rintro x ⟨k,j,diff⟩
    by_cases e : (x : ZMod p) = i
    · exact (periodic h x i e).mpr hi
    · simp [f,e] at diff
  · intro k
    exact Coordinates.along (fun x => (u (.inl h) x,f x k))

def RunChecks (b : Cell → Book.Wire N l → Prop) :=
  Probes N (Q N) (fun t x => b (x,0) (.horizontal t)) ∧
  Probes N (P N) (fun t y => b (0,y) (.vertical t))

variable [NeZero N]
theorem checked_of_runs {b : Cell → Book.Wire N l → Prop} (d : Decoded N l b)
    (seen : Hits N l b) (runs : RunChecks N l b) : Checked N l b :=
  ⟨check_of_hits N d.xSelectors (seen false) runs.1,
    check_of_hits N d.ySelectors (seen true) runs.2⟩

def WithSelectors :=
  System N l (Pos.tests N l) (fun u : Empty => u.elim) (fun u : Empty => u.elim)
    (fun u : Empty => u.elim) (selected N l)

theorem with_selectors (big : 6 ≤ N) (div : 3 ∣ N) :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ WithSelectors N l) ∧
      (Tiles shape → ∃ b, Delivery N l (Values N) (legal N l)
        (additional N l (firing N l (selected N l))) b ∧
        Decoded N l b ∧ Hits N l b ∧ (RunChecks N l b → Problem (N,l))) := by
  have impl : Implemented N l (Labels N l) (selected N l) := by
    intro f
    obtain ⟨q⟩ := implement_quiet N l f
    obtain ⟨s⟩ := implement_selectors N l f
    exact ⟨q.both s⟩
  obtain ⟨shape,ne,sym,e,_⟩ := compile N l (Pos.tests N l) (fun u : Empty => u.elim)
    (fun u : Empty => u.elim) (fun u : Empty => u.elim) _ impl (Pos.valid N l)
  refine ⟨shape,ne,sym,e,fun h => ?_⟩
  have enhanced := augment N l _ _ _ (selected N l) (fun _ _ q => q.1) (e.mp h)
  obtain ⟨b,hb,d⟩ := VertexTests.read N l _ _ _ _ _ enhanced
  have seen := hits N l hb
  exact ⟨b,hb,d,seen,fun runs =>
    decode N l b (d.signals (checked_of_runs N l d seen runs)) big div⟩

end
end QuarterTurns.Circuit.Layout.VertexTests
