import QuarterTurns.AddressPlanes

/-! One physical comparison seed for each axis. Varying the first
low coordinate preserves the cell and every other address coordinate. -/
namespace QuarterTurns.Circuit.Layout.Book
open Function Parameters Layers Channel Lift Bundle Copies Address
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) (i : Axis N l)

def smallPort : Ports N l := .inr ⟨(some i,0),by simp⟩
def bigPort : Ports N l := .inr ⟨(some i,4),by simp⟩
def digitPort : Ports N l := .inr ⟨(some i,7),by simp⟩
abbrev Left := Mod N l (smallPort N l i)
abbrev Right := Mod N l (bigPort N l i)
abbrev Private := Mod N l (digitPort N l i)

theorem comparison_sizes :
    Fintype.card (Letters N l i) < Right N l i ∧
    ¬ Left N l i ∣ Fintype.card (Letters N l i) := by
  let t := Number.start (Number.tag i)
  rw [ZMod.card]
  change prime N (t+3) < prime N (t+4) ∧ ¬ prime N (t+0) ∣ prime N (t+3)
  exact ⟨increasing N (by omega),(isPrime N _).coprime_iff_not_dvd.mp
    (Parameters.coprime _ (by omega))⟩

abbrev Tests := Σ j : Axis N l, Option (AuxActivity.Tone (Left N l j) (Right N l j))
variable [NeZero N]
def comparator : AuxActivity.Seed (spin N l) (reply N l) (Left N l i) (Right N l i) (Private N l i) :=
  seed N l (smallPort N l i) (bigPort N l i) (digitPort N l i)
    (by simp [smallPort,bigPort]) (by simp [smallPort,digitPort]) (by simp [bigPort,digitPort])
    (axisData i).m (axisData i).n

def compareTests (g : Tests N l) :=
  (comparator N l g.1).tests (slot N l (some g.1) false) (step N l (some g.1) false) g.2

theorem compare_valid (g : Tests N l) : (compareTests N l g).Nonempty :=
  (comparator N l g.1).valid _ _ _

abbrev compareRule := (comparator N l i).rule

variable {M : Set (W N l × D N l)} (base : Exact M (offsets (win N l) 0))
    (pass : ∀ g r, Exact M (fun z : ↥(compareTests N l g) =>
      Orbit.spin (Prod.map (spin N l) (reply N l)) r z.val))

include pass in
theorem compare_fires (w : W N l) :
    Guard.Fires (compareRule N l i) base (fun u => w-step N l (some i) false u) := by
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  exact (comparator N l i).fires (slot N l (some i) false) (step N l (some i) false) base inj rot
    (comparison_sizes N l i).1 (comparison_sizes N l i).2 (fun t => pass ⟨i,t⟩) w

variable {E : Type} (L : E → Type) {a : W N l → Labels N l L} (aff : Affine N l L a)

include aff pass in
theorem hit (z : Cell) (b : Addr N l) {Y : Type} (f : W N l → Y) (allowed : Y → Prop)
    (rule : Guard.Allows (compareRule N l i) base f allowed) :
    ∃ w : W N l, w.1.1 = Core.plane N (P N) (Q N) z ∧
      Same i (address N l L (a w)) b ∧ allowed (f w) := by
  obtain ⟨r,hr⟩ := planes N l L aff b
  obtain ⟨u,hu⟩ := compare_fires N l i base pass (pos N l r z)
  refine ⟨pos N l r z - step N l (some i) false u,?_,?_,by_contra fun h => (rule _ h _).2 rfl hu⟩
  · exact sub_zero _
  · rw [← hr z]
    exact same_line N l L aff _ _ _

end
end QuarterTurns.Circuit.Layout.Book
