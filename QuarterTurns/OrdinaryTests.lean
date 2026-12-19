import QuarterTurns.Ignore
import QuarterTurns.PositionTests

/-! A finite family of tests for a single ordinary channel, shared
by every choice of symbol. The zero shift gives the basic test. -/
namespace QuarterTurns.Ordinary
open Function Blocks Channel Lift Orbit RotatedClock
open scoped Classical

theorem of_image {G T : Type} [AddCommGroup G] [Fintype T]
    {E : Set G} {r : T → G} (inj : Injective r)
    (test : Exact E (fun t : ↥(Finset.univ.image r) => t.val)) : Exact E r := by
  intro z
  obtain ⟨⟨y,h⟩,hy,unique⟩ := test z
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨t,hy,fun x hx => inj (congrArg Subtype.val
    (unique ⟨r x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩ hx))⟩

theorem line_inj {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (C : Blocks.Clock A B) : Injective (lineOffsets C D) := by
  rintro ⟨_,d,x⟩ ⟨_,e,y⟩ h
  simp [lineOffsets,test,batch,move] at h
  exact Prod.ext rfl (Prod.ext (distinct C (Prod.ext h.2 h.1.1)) h.1.2)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (a : Clock.Multiplier (ZMod p)) (b : Clock.Multiplier (ZMod q))
    (X : Eigen.Data p) (Y : Eigen.Data q)
    {D : Type} [AddCommGroup D] [Fintype D] (u : D ≃+ D)

noncomputable def imageOf {G T : Type} [Fintype T] (f : T → G) : Finset G :=
  Finset.univ.image f

theorem imageOf_nonempty {G T : Type} [Fintype T] [Nonempty T] (f : T → G) :
    (imageOf f).Nonempty := Finset.univ_nonempty.image _

noncomputable def tests (D : Type) [AddCommGroup D] [Fintype D] :
    Option (ZMod p × ZMod q) → Finset (Space (ZMod p) (ZMod q) D)
  | none => imageOf (lineOffsets (Clock.offsets a b false) D)
  | some g => imageOf (ignoreOffsets g)

theorem nonempty (i : Option (ZMod p × ZMod q)) : (tests a b D i).Nonempty := by
  cases i <;> exact imageOf_nonempty _

def Pass (E : Set (Space (ZMod p) (ZMod q) D)) :=
  ∀ i k, Exact E (fun x : ↥(tests a b D i) => spin (turn X Y u) k x.val)

variable {J : Type} [DecidableEq J] {I H K : J → Type} [∀ i, AddCommGroup (K i)]
    [Fintype (∀ j, K j)] (v : (∀ j, K j) ≃+ (∀ j, K j))
    (P : ∀ i, K i ≃ Slot (I i) (H i) (ZMod p) (ZMod q)) (j : J)

theorem realize : Pass a b X Y v (graph P j) := by
  intro i k
  cases i with
  | none =>
    exact PositionSeed.finite_test _ (lineOffsets (Clock.offsets a b false) (∀ i, K i))
      (spin (turn X Y v) k) (turns j a b X Y v P k)
  | some g =>
    exact PositionSeed.finite_test _ (ignoreOffsets g)
      (spin (turn X Y v) k) (ignore_turns X Y v (ignore_graph P j) k g)

omit [DecidableEq J] in
theorem decode_plain [Fintype J] {E : Set (Space (ZMod p) (ZMod q) (∀ i, K i))}
    (plain : ∀ i, Exact E (fun x : ↥(tests a b (∀ i, K i) i) => x.val)) :
    ∃ base : Exact E (offsets (fun _ : Unit => 0) 0),
      (∀ s k, (output base (s,k)).1 = (output base (0,k)).1) ∧
      ∃ j, Symbol.Uses (fun k => (output base (0,k)).1) j := by
  have fixed (g : ZMod p × ZMod q) : Exact E (ignoreOffsets g) := by
    apply of_image
    · exact Channel.injective (fun _ _ _ => Subsingleton.elim _ _) _
    · exact plain (some g)
  have base : Exact E (offsets (fun _ : Unit => 0) 0) := by
    have eq : ignoreOffsets (D := ∀ i, K i) (0 : ZMod p × ZMod q) =
        offsets (fun _ : Unit => 0) 0 := by
      funext x
      simp [ignoreOffsets,shift,offsets]
    rw [← eq]
    exact fixed 0
  refine ⟨base,(ignores base).mp fixed,force a b base fixed ?_⟩
  apply of_image (line_inj _)
  exact plain none

omit [DecidableEq J] in
theorem decode [Fintype J] {E : Set (Space (ZMod p) (ZMod q) (∀ i, K i))}
    (h : Pass a b X Y v E) :
    ∃ base : Exact E (offsets (fun _ : Unit => 0) 0),
      (∀ s k, (output base (s,k)).1 = (output base (0,k)).1) ∧
      ∃ j, Symbol.Uses (fun k => (output base (0,k)).1) j :=
  decode_plain a b (fun i => h i 0)

end QuarterTurns.Ordinary
