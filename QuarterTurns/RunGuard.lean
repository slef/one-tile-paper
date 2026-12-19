import QuarterTurns.SelectorCompiler

/-! Two ordinary permission bits per axis. The first and second seed
may each vary only with permission. On a run vertex the pointwise
test excludes simultaneous permissions wherever its wire is true. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Position Guard Channel Lift Bundle Copies Book
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

/-- On columns retain x, ξ, η. On rows retain y, ξ, η. -/
def retain (s : Bool) : Base N →+ ZMod N × Coord (P N) × Coord (Q N) where
  toFun w := (if s then w.1.1 else w.1.2,w.2.1.1,w.2.2.1)
  map_zero' := by cases s <;> rfl
  map_add' _ _ := by cases s <;> rfl

variable [NeZero N]
def flagLock (s : Bool) : Request N l :=
  fun a _ => Locked N l (retain N s) (fun w => F N l (Labels N l) (a w))
    (fun w => flags N l (a w) s)

def keyLine (s j : Bool) :=
  let k := (Pos.seed N l s j).key
  lines (twice N l) k (map_neg k) (map_zero k)

abbrev Denial := Bool × Σ j : Bool, {f : Flags // f j ≠ true}

def deny (g : Denial) : Request N l :=
  Guard.seedRequest (L := lab N l (Labels N l)) (primary N l)
    (keyLine N l g.1 g.2.1) (Pos.seed N l g.1 g.2.1).colour
    (.inl none) (permission N l g.1) g.2.2.val

def runGuards : Request N l := fun a d =>
  (∀ s, flagLock N l s a d) ∧ (∀ g, deny N l g a d)

theorem implement_runs : Implemented N l (Labels N l) (runGuards N l) := by
  intro f
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  have ex (s : Bool) : Nonempty (Constraint f (win N l) (spin N l) (reply N l)
      (flagLock N l s)) := by
    let a := Guard.supportConstraint f (reply N l) inj rot _ (keep_closed N l) (permission N l s)
    let b := Guard.pairConstraint f (reply N l) inj rot (primary N l) (preserve N l (retain N s))
      (.inl none) (permission N l s) (by simp [permission])
    exact ⟨a.both b⟩
  let c := Constraint.all (req := flagLock N l) (fun s => Classical.choice (ex s))
  refine ⟨c.both (Constraint.all (req := deny N l) (fun g => ?_))⟩
  exact Guard.seedConstraint f inj rot (primary N l)
    (keyLine N l g.1 g.2.1) (Pos.seed N l g.1 g.2.1).colour
    (.inl none) (permission N l g.1) g.2.2.val (by simp [permission])
    (Pos.seed N l g.1 g.2.1).onto

variable {a : W N l → Data N l} {d : W N l → D N l}

theorem permitted (tests : runGuards N l a d) (live : Live N l (Labels N l) a)
    (dep : Factors (Layout.read N l none) (fun w => F N l (Labels N l) (a w)))
    (act : Active N l d) (s j : Bool) (z : W N l) :
    ∃ v, flags N l (a (z - Pos.line N l s v)) s j = true := by
  obtain ⟨v,x,y,ne⟩ := act s j z
  refine ⟨v,?_⟩
  by_contra no
  let w := z - Pos.line N l s v
  have fixed := enabled N l (keyLine N l s j) dep live
    (tests.2 (s,⟨j,flags N l (a w) s,no⟩)) w rfl
  exact ne ((fixed (lift x)).trans (fixed (lift y)).symm)

end
end QuarterTurns.Circuit.Layout.VertexTests
