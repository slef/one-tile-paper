import QuarterTurns.Factors

/-! Composition of Sections 1 and 2. Add T₀ to an arbitrary family of
further tests. The resulting single tile is characterized by the bar
planes read at any chosen target phases. -/

namespace QuarterTurns.Layers.Layer
open Function Lift Orbit
open scoped Classical
noncomputable section

variable {G A B H I : Type} [AddCommGroup G]
    (F : Layer G A B H) [Nonempty A] [Fintype B] [Nonempty B]

omit [Fintype B] [Nonempty B] in
theorem offset_injective : Injective F.offset := by
  intro b c e
  let a := Classical.arbitrary A
  have eq : (a,b) = (a,c) := F.transversal.1 (by simp [e])
  exact (Prod.mk.inj eq).2

def basic : Finset G := Finset.univ.image F.offset

def indexBasic : B ≃ ↥F.basic :=
  let f : B → ↥F.basic := fun b => ⟨F.offset b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩
  Equiv.ofBijective f (by
    refine ⟨fun _ _ h => F.offset_injective (congrArg Subtype.val h),?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨b,rfl⟩)

omit [Nonempty B] in
theorem basic_iff (S : Set G) (k : Fin 4) :
    Exact S (fun t : ↥F.basic => spin F.turn k t.val) ↔
    Exact S (fun b => spin F.turn k (F.offset b)) := by
  apply forall_congr'
  intro z
  symm
  apply F.indexBasic.existsUnique_congr
  intro b
  rfl

variable (T : I → Finset G) (valid : ∀ i, (T i).Nonempty)

/-- These conditions concern only the common finite subset of G. -/
def Tests (S : Set G) : Prop :=
  (∀ k, Exact S (fun b => spin F.turn k (F.offset b))) ∧
  ∀ i k, Exact S (fun t : ↥(T i) => spin F.turn k t.val)

omit [Nonempty A] [Fintype B] [Nonempty B] in
theorem basic_exact {S : Set G} (h : F.Tests T S) : Exact S F.offset := h.1 0

variable [Fintype G] [Fintype I]

def batch (valid : ∀ i, (T i).Nonempty) : Batch where
  G := G
  π := F.π
  surj := F.onto
  ρ := F.turn
  compat := F.commutes
  I := Option I
  first := none
  test := fun i => i.elim F.basic T
  nonempty := by
    rintro (_|i)
    · exact ⟨_,Finset.mem_image.mpr ⟨Classical.arbitrary B,Finset.mem_univ _,rfl⟩⟩
    · exact valid i
  d := F.d
  positive := by exact_mod_cast F.pos

include valid

theorem tests_iff (S : Set G) :
    (∀ i k, Exact S (fun t : ↥((F.batch T valid).test i) =>
      spin (F.batch T valid).ρ k t.val)) ↔ F.Tests T S := by
  constructor
  · intro h
    exact ⟨fun k => (F.basic_iff S k).mp (h none k),fun i k => h (some i) k⟩
  · rintro ⟨base,extra⟩ (_|i) k
    · exact (F.basic_iff S k).mpr (base k)
    · exact extra i k

theorem one_tile :
    Tiles (F.batch T valid).plan.tile ↔
      ∃ (S : Set G) (h : F.Tests T S), ∀ a, ∃ P,
        Read.Respects (F.record (F.basic_exact T h) a) P := by
  rw [Batch.correct]
  constructor
  · rintro ⟨S,h,part⟩
    have hh := (F.tests_iff T valid S).mp h
    exact ⟨S,hh,(F.bar_iff (F.basic_exact T hh)).mp part⟩
  · rintro ⟨S,h,planes⟩
    exact ⟨S,(F.tests_iff T valid S).mpr h,(F.bar_iff (F.basic_exact T h)).mpr planes⟩

theorem periodic_planes {n : ℤ} (hn : 0 < n)
    (tile : Periodic.Tiling n (F.batch T valid).plan.tile) :
    ∃ (S : Set G) (h : F.Tests T S), ∀ a, ∃ P,
      Periodic.Repeats n P ∧ Read.Respects (F.record (F.basic_exact T h) a) P := by
  obtain ⟨S,exactS,bars⟩ := Periodic.combine _ hn tile
  have h := (F.tests_iff T valid S).mp exactS
  exact ⟨S,h,F.periodic_read (F.basic_exact T h) bars⟩

end
end QuarterTurns.Layers.Layer
