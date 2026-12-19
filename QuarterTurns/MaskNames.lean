import QuarterTurns.MaskProof
import QuarterTurns.MaskModel

/-! Give the abstract quotient representatives on the integer lattice.
The numerical check knows only the deck and the two lists of origins. -/
namespace QuarterTurns.Mask.Model
open Function Certificate Layers Lift Numerical Orbit Square Read
noncomputable section
open scoped Classical
variable {d : Rectangles.Data} (F : Model d)

def names (T : Set F.G) : Shape :=
  ((grid F.M.m).filter fun z => decide (F.M.π z ∈ T)).map (canon F.M.m)

theorem represents (T : Set F.G) (g : F.G) :
    g ∈ T ↔ ∃ z ∈ F.names T, F.M.π z = g := by
  constructor
  · intro hg
    obtain ⟨x,rfl⟩ := F.M.onto g
    refine ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨inside F.positive x,?_⟩,rfl⟩,?_⟩
    · simpa [canon_eq]
    · rw [canon_eq,canon_eq]
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    rw [canon_eq]
    exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem distinct {T : Set F.G} {x y : Cell} (hx : x ∈ F.names T) (hy : y ∈ F.names T)
    (e : F.M.π x = F.M.π y) : x = y := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  rw [canon_eq,canon_eq] at e
  exact (canon_iff _ _ _).mpr ((F.M.same _ _).mp e)

def line (i : F.I) := F.names (F.tests i)
def deck : Deck := (F.line F.first,Finset.univ.toList.map F.line)
def input : Data := (F.M.m,F.M.d,F.deck)
def targets := F.names (Set.range F.M.target)

theorem lists : Lists F.M F.deck F.tests where
  sound := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl|e
    · exact ⟨F.first,F.represents _⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact ⟨i,F.represents _⟩
  full i := ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩),F.represents _⟩

theorem legal : Legal F.input := F.lists.legal F.positive F.valid

def Pass (S : Set F.G) :=
  ∀ i k, Exact S (fun y : ↥(F.tests i) => spin F.M.turn k y.val)

theorem pass_iff {e : Shape} {S : Set F.G} (eq : cells F.input.1 e = F.M.π ⁻¹' S) :
    passes F.input.1 F.input.2.2 e ↔ F.Pass S := by
  erw [passes_iff F.M F.positive eq F.deck]
  constructor
  · intro test i k
    obtain ⟨l,hl,hi⟩ := F.lists.full i
    exact (exact_row F.M F.positive hi S k).mp
      (test _ ((mem_clean _ _ _).mpr ⟨l,hl,rfl⟩) k)
  · intro test s hs k
    obtain ⟨l,hl,rfl⟩ := (mem_clean _ _ _).mp hs
    obtain ⟨i,hi⟩ := F.lists.sound l hl
    exact (exact_row F.M F.positive hi S k).mpr (test i k)

theorem find_target (a : F.A) : ∃ z ∈ F.targets, F.M.π z = F.M.target a :=
  (F.represents _ _).mp ⟨a,rfl⟩

theorem target_of {x : Cell} (hx : x ∈ F.targets) : ∃ a, F.M.target a = F.M.π x :=
  (F.represents _ _).mpr ⟨_,hx,rfl⟩

theorem find_offset (b : F.B) : ∃ z ∈ baseRow F.input, F.M.π z = F.M.offset b := by
  obtain ⟨z,hz,e⟩ := (F.represents _ _).mp ((F.base _).mpr ⟨b,rfl⟩)
  exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,(canon_eq F.M z).trans e⟩

theorem offset_of {x : Cell} (hx : x ∈ baseRow F.input) : ∃ b, F.M.offset b = F.M.π x := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  erw [canon_eq F.M]
  exact (F.base _).mp ((F.represents _ _).mpr ⟨z,hz,rfl⟩)

theorem chart : transversal F.input.2.1 F.targets (baseRow F.input) := by
  constructor
  · intro z _
    obtain ⟨⟨a,b⟩,e⟩ := F.M.transversal.2 (F.M.label (F.M.π z))
    obtain ⟨x,hx,ex⟩ := F.find_target a
    obtain ⟨y,hy,ey⟩ := F.find_offset b
    refine ⟨x,hx,y,hy,(F.M.coset _ _).mp ?_⟩
    rw [map_sub,ex,ey]
    exact e.symm
  · intro x hx y hy u hu v hv eq
    obtain ⟨a,ea⟩ := F.target_of hx
    obtain ⟨b,eb⟩ := F.offset_of hy
    obtain ⟨c,ec⟩ := F.target_of hu
    obtain ⟨f,ef⟩ := F.offset_of hv
    have e := (F.M.coset _ _).mpr eq
    rw [map_sub,map_sub,← ea,← eb,← ec,← ef] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (F.M.transversal.1 (a₁ := (a,b)) (a₂ := (c,f)) e)
    exact ⟨F.distinct hx hu (ea.symm.trans ec),congrArg Subtype.val
      (projected F.M F.positive F.deck.1
        (a₁ := ⟨y,List.mem_toFinset.mpr hy⟩) (a₂ := ⟨v,List.mem_toFinset.mpr hv⟩)
        (eb.symm.trans ef))⟩

end
end QuarterTurns.Mask.Model
