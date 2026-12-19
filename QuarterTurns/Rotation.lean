import QuarterTurns.BasicTest

/-! Rotating a witness to choose the active frame. The test family
is invariant, but the witness itself need not have this symmetry. -/
namespace QuarterTurns.Rotation
open Function Lift Orbit Layers

def lattice : Cell ≃+ Cell where
  toFun := J
  invFun := fun x => (x.2,-x.1)
  left_inv := fun _ => by simp [J]
  right_inv := fun _ => by simp [J]
  map_add' := fun _ _ => by simp [J,add_comm]

def pull (A : Set (Bool × Cell)) : Set (Bool × Cell) := {p | (!p.1,J p.2) ∈ A}

def flip (k : Bool) (j : Fin 3) := if k then Fin.rev j else j

theorem flip_twice (k : Bool) (j : Fin 3) : flip k (flip k j) = j := by
  cases k <;> simp [flip]

def entries (A : Set (Bool × Cell)) : Entries (pull A) ≃ Entries A where
  toFun := fun ⟨⟨⟨k,x⟩,h⟩,j⟩ => (⟨(!k,J x),h⟩,flip k j)
  invFun := fun ⟨⟨⟨k,x⟩,h⟩,j⟩ =>
    (⟨(!k,lattice.symm x),by
      change (!(!k),lattice (lattice.symm x)) ∈ A
      simpa⟩,flip (!k) j)
  left_inv := by
    rintro ⟨⟨⟨k,x⟩,h⟩,j⟩
    simp [flip_twice]; exact lattice.symm_apply_apply _
  right_inv := by
    rintro ⟨⟨⟨k,x⟩,h⟩,j⟩
    simp [flip_twice]; exact lattice.apply_symm_apply _

theorem rotated (d : ℤ) (A : Set (Bool × Cell)) (p : Entries (pull A)) :
    J (points d (pull A) p) = points d A (entries A p) := by
  rcases p with ⟨⟨⟨k,x⟩,h⟩,j⟩
  cases k <;> fin_cases j <;> simp [J,points,barPoint,entries,flip,Fin.rev,add_comm]

variable {A : Set (Bool × Cell)} {E : Set Cell} {d n : ℤ}

theorem transfer (inj : Injective (points d A)) (eq : Set.range (points d A) = E) :
    Injective (points d (pull A)) ∧ Set.range (points d (pull A)) = J ⁻¹' E := by
  constructor
  · intro p q e
    apply (entries A).injective
    apply inj
    rw [← rotated,← rotated,e]
  · ext x
    rw [Set.mem_preimage,← eq]
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(rotated d A p).symm⟩
    · rintro ⟨p,hp⟩
      obtain ⟨q,rfl⟩ := (entries A).surjective p
      exact ⟨q,lattice.injective ((rotated d A q).trans hp)⟩

theorem partition (h : Partition d E) : Partition d (J ⁻¹' E) := by
  obtain ⟨A,inj,eq⟩ := h
  exact ⟨_,transfer inj eq⟩

theorem periodic (h : Periodic.Bars n d E) : Periodic.Bars n d (J ⁻¹' E) := by
  obtain ⟨A,per,inj,eq⟩ := h
  refine ⟨_,?_,transfer inj eq⟩
  intro k x v
  change (!k,lattice (x+n • v)) ∈ A ↔ (!k,lattice x) ∈ A
  rw [map_add,map_zsmul]
  exact per _ _ _

variable {G U B H T : Type} [AddCommGroup G] (F : Layer G U B H)

theorem turn_cycle : Cycle F.turn := by
  intro z
  obtain ⟨x,rfl⟩ := F.onto z
  simp only [← F.commutes,Batch.cycleJ x]

theorem turn_sub (x y : G) : F.turn (x-y) = F.turn x - F.turn y := by
  obtain ⟨x,rfl⟩ := F.onto x
  obtain ⟨y,rfl⟩ := F.onto y
  rw [← map_sub,← F.commutes,← F.commutes,← F.commutes,← map_sub]
  exact congrArg F.π (map_sub lattice _ _)

theorem rotate_exact {S : Set G} {w : T → G}
    (h : ∀ k, Exact S (fun t => spin F.turn k (w t))) (k : Fin 4) :
    Exact (F.turn ⁻¹' S) (fun t => spin F.turn k (w t)) := by
  intro z
  simpa only [Set.mem_preimage,turn_sub,step (turn_cycle F)] using h (k+1) (F.turn z)

theorem preimage (S : Set G) :
    F.π ⁻¹' (F.turn ⁻¹' S) = J ⁻¹' (F.π ⁻¹' S) := by
  ext x
  simp [F.commutes]

variable {I : Type} {tests : I → Finset G} {S : Set G}

theorem all_tests (h : F.Tests tests S) : F.Tests tests (F.turn ⁻¹' S) :=
  ⟨rotate_exact F h.1,fun i => rotate_exact F (h.2 i)⟩

theorem reorient (h : F.Tests tests S) (bars : Partition F.d (F.π ⁻¹' S)) :
    F.Tests tests (F.turn ⁻¹' S) ∧ Partition F.d (F.π ⁻¹' (F.turn ⁻¹' S)) :=
  ⟨all_tests F h,by rw [preimage]; exact partition bars⟩

theorem reorient_periodic (h : F.Tests tests S) (bars : Periodic.Bars n F.d (F.π ⁻¹' S)) :
    F.Tests tests (F.turn ⁻¹' S) ∧ Periodic.Bars n F.d (F.π ⁻¹' (F.turn ⁻¹' S)) :=
  ⟨all_tests F h,by rw [preimage]; exact periodic bars⟩

end QuarterTurns.Rotation
