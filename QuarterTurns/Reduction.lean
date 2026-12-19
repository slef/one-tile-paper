import QuarterTurns.Assembly

/-! Composition of the packing and quotient stages. All hypotheses on
the packed table data are finite incidence conditions when G, A, I and
the basis are finite. No tiling implication is part of the data. -/

namespace QuarterTurns.Reduction
open Function Square Lift

variable {T A I G : Type} [AddCommGroup G] {π : Cell →+ G}
    {d : ℤ} {U : Table} {r : T → Cell}

def displacement (d : ℤ) (p : Bool × Fin 3) := barPoint d (p.1,0) p.2

structure Direct (d : ℤ) (r : T → Cell) (U : Table) where
  idx : (T × Bool × Fin 3) ≃ ↥U
  spec : ∀ t k j, (idx (t,k,j)).val = (k,r t + displacement d (k,j))

def Occupied (X : Config) : Set (Bool × Cell) := {p | X p = 1}

private theorem point_eq (p : Bool × Cell) (j : Fin 3) :
    barPoint d p j = p.2 + displacement d (p.1,j) := by
  simp [displacement,barPoint]

theorem table_iff (D : Direct d r U) (X : Config) :
    (∀ z, count U 1 X z = 1) ↔ Equation d (Occupied X) r := by
  have hc (z : Cell) : count U 1 X z = 1 ↔
      ∃! q : T × Bool × Fin 3, (q.2.1, z-(r q.1 + displacement d q.2)) ∈ Occupied X := by
    unfold count
    rw [← Finset.sum_finset_coe _ U, sum_one]
    symm
    apply D.idx.existsUnique_congr
    rintro ⟨t,k,j⟩
    simp [D.spec,Occupied]
  simp_rw [hc]
  unfold Equation
  rw [bijective_iff_existsUnique]
  apply forall_congr'
  intro z
  constructor
  · rintro ⟨⟨t,k,j⟩,hp,hu⟩
    refine ⟨(t,⟨(k,z-(r t+displacement d (k,j))),hp⟩,j),?_,?_⟩
    · simp only [points,point_eq]; abel
    · rintro ⟨s,⟨⟨b,x⟩,hx⟩,l⟩ he
      simp only [points,point_eq] at he
      have ex : z-(r s+displacement d (b,l)) = x := by rw [← he]; abel
      have eq := hu (s,b,l) (by dsimp; rw [ex]; exact hx)
      obtain ⟨rfl,rfl,rfl⟩ := by simpa only [Prod.mk.injEq] using eq
      simp [ex]
  · rintro ⟨⟨t,⟨⟨k,x⟩,hx⟩,j⟩,he,hu⟩
    simp only [points,point_eq] at he
    refine ⟨(t,k,j),?_,?_⟩
    · dsimp
      rw [show z-(r t+displacement d (k,j)) = x by rw [← he]; abel]
      exact hx
    · rintro ⟨s,b,l⟩ hb
      have eq := hu (s,⟨(b,z-(r s+displacement d (b,l))),hb⟩,l)
        (by simp only [points,point_eq]; abel)
      exact congrArg (fun p : T × Entries (Occupied X) =>
        (p.1,p.2.1.val.1,p.2.2)) eq

/-- All original and modified lifts must occur. Extra tables may be
any direct lift of a test already imposed in the finite quotient. -/
structure Realizes (F : Family π I) (M : Mask A) (d : ℤ) where
  original : ∀ i, ∃ a, Nonempty (Direct d (F.original i) (M.U a))
  modified : ∀ b ∈ F.basis, ∃ a, Nonempty (Direct d (F.moved b) (M.U a))
  all : ∀ a, ∃ i, ∃ s : F.idx i → Cell, π ∘ s = π ∘ F.original i ∧
    Nonempty (Direct d s (M.U a))

variable [Fintype A] {F : Family π I} {M : Mask A}

omit [Fintype A] in
theorem finite_iff (onto : Surjective π) (lifted : Realizes F M d) :
    (∃ X, M.Common X) ↔ F.FiniteTests d := by
  classical
  constructor
  · rintro ⟨X,h⟩
    apply (F.equations_iff onto d).mp
    refine ⟨Occupied X, fun i => ?_, fun b hb => ?_⟩
    · obtain ⟨a,⟨D⟩⟩ := lifted.original i
      exact (table_iff D X).mp (h a)
    · obtain ⟨a,⟨D⟩⟩ := lifted.modified b hb
      exact (table_iff D X).mp (h a)
  · rintro ⟨S,hs,B,hb,he⟩
    let X : Config := fun p => if p ∈ B then 1 else 0
    have occ : Occupied X = B := by ext; simp [Occupied,X]
    refine ⟨X,fun a => ?_⟩
    obtain ⟨i,s,eq,⟨D⟩⟩ := lifted.all a
    apply (table_iff D X).mpr
    rw [occ,equation_iff hb,he,lift_iff π onto,eq]
    exact hs i

/-- Lemma 2 for supplied finite mask and lift data. -/
theorem one_tile_iff_tests (onto : Surjective π) (lifted : Realizes F M d)
    {L : A → Shape} {S : Shape} (assembly : Assembled M L S)
    (bars : ∀ a, HasBars (M.U a) (L a) d) (symmetry : Invariant S) :
    Tiles (triple S (M.m*d)) ↔ F.FiniteTests d :=
  (Mask.one_tile assembly bars symmetry).trans (finite_iff onto lifted)

omit [Fintype A] in
/-- Rotation on the representative indices suffices. No global
symmetry hypothesis on the assembled tile is needed. -/
theorem invariant_of_rotation {L : A → Shape} {S : Shape} (assembly : Assembled M L S)
    (rot : ∀ a, ∃ b, M.W b = D (M.W a) ∧ ∀ x ∈ L a, J x ∈ L b) :
    Invariant S := by
  have step (x : Cell) (hx : x ∈ S) : D x ∈ S := by
    obtain ⟨a,v,hv,rfl⟩ := (assembly _).mp hx
    obtain ⟨b,hb,hj⟩ := rot a
    refine (assembly _).mpr ⟨b,J v,hj v hv,?_⟩
    rw [hb]
    simp [J,D,Prod.ext_iff]
    omega
  intro x
  refine ⟨fun h => ?_,step x⟩
  have e : D (D (D (D x))) = x := by simp [D]
  simpa only [e] using step _ (step _ (step _ h))

/-- The mask that will be fed to the primitive-recursive triple constructor. -/
def assemble (M : Mask A) (L : A → Shape) (as : List A) : Shape :=
  as.flatMap fun a => (L a).map fun x => M.W a + M.m • x

omit [Fintype A] in
theorem assemble_correct (M : Mask A) (L : A → Shape) (as : List A)
    (all : ∀ a, a ∈ as) : Assembled M L (assemble M L as) := by
  intro x
  simp [assemble,all,eq_comm]

end QuarterTurns.Reduction
