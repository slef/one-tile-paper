import QuarterTurns.Reduction

/-! Reading and reconstructing the separate bar planes in Lemma 3.
Input labels index planes. Output labels identify the cosets inside each
plane. This statement takes their lattice parametrization as data. -/

namespace QuarterTurns.Read
open Function Lift

variable {α β : Type}

def Respects (c : Cell → β) (B : Set (Bool × Cell)) : Prop :=
  Bijective (points 1 B) ∧ ∀ p ∈ B, ∀ j, c (barPoint 1 p j) = c p.2

structure Chart (d : ℤ) (E : Set Cell) (c : α → Cell → β) where
  coord : (α × β × Cell) ≃ Cell
  graph : ∀ a b x, coord (a,b,x) ∈ E ↔ b = c a x
  step : ∀ a b k x j,
    barPoint d (k,coord (a,b,x)) j = coord (a,b,barPoint 1 (k,x) j)

variable {d : ℤ} {E : Set Cell} {c : α → Cell → β} (C : Chart d E c)
include C

def project (A : Set (Bool × Cell)) (a : α) : Set (Bool × Cell) :=
  {p | ∃ b, (p.1,C.coord (a,b,p.2)) ∈ A}

theorem projected (A : Set (Bool × Cell)) (inj : Injective (points d A))
    (rangeA : Set.range (points d A) = E) (a : α) : Respects (c a) (project C A a) := by
  subst E
  let B : Set (Bool × Cell) := {p | ∃ b, (p.1,C.coord (a,b,p.2)) ∈ A}
  have fixed (k : Bool) (x : Cell) (b : β) (hp : (k,C.coord (a,b,x)) ∈ A)
      (j : Fin 3) : b = c a (barPoint 1 (k,x) j) := by
    apply (C.graph _ _ _).mp
    rw [← C.step]
    exact ⟨(⟨_,hp⟩,j),rfl⟩
  have respect : ∀ p ∈ B, ∀ j, c a (barPoint 1 p j) = c a p.2 := by
    rintro ⟨k,x⟩ ⟨b,hb⟩ j
    rw [← fixed k x b hb j]
    simpa [barPoint,show ((0,0) : Cell) = 0 from rfl] using fixed k x b hb 1
  refine ⟨⟨?_,?_⟩, respect⟩
  · rintro ⟨⟨⟨k,x⟩,hk⟩,j⟩ ⟨⟨⟨l,y⟩,hl⟩,j'⟩ he
    change barPoint 1 (k,x) j = barPoint 1 (l,y) j' at he
    obtain ⟨b,hb⟩ := hk
    obtain ⟨b',hb'⟩ := hl
    have eq : b = b' := by rw [fixed k x b hb j,he,← fixed l y b' hb' j']
    subst b'
    have hpt : barPoint d (k,C.coord (a,b,x)) j = barPoint d (l,C.coord (a,b,y)) j' := by
      rw [C.step,C.step,he]
    have same := inj (a₁ := (⟨_,hb⟩,j)) (a₂ := (⟨_,hb'⟩,j')) hpt
    simpa [Entries,Subtype.ext_iff] using same
  · intro x
    have hmem := (C.graph a (c a x) x).mpr rfl
    obtain ⟨⟨⟨⟨k,y⟩,hy⟩,j⟩,e⟩ := hmem
    obtain ⟨⟨a',b,z⟩,rfl⟩ := C.coord.surjective y
    change barPoint d (k,C.coord (a',b,z)) j = C.coord (a,c a x,x) at e
    rw [C.step] at e
    obtain ⟨rfl,_,he⟩ := by simpa only [Equiv.apply_eq_iff_eq,Prod.mk.injEq] using e
    exact ⟨(⟨(k,z),b,hy⟩,j),he⟩

theorem read (h : Partition d E) (a : α) : ∃ B, Respects (c a) B := by
  obtain ⟨A,inj,rangeA⟩ := h
  exact ⟨_,projected C A inj rangeA a⟩

theorem reconstruct (h : ∀ a, ∃ B, Respects (c a) B) : Partition d E := by
  choose B hB using h
  let A : Set (Bool × Cell) := {p | ∃ a x, (p.1,x) ∈ B a ∧ C.coord (a,c a x,x) = p.2}
  have step (a : α) (k : Bool) (x : Cell) (hx : (k,x) ∈ B a) (j : Fin 3) :
      barPoint d (k,C.coord (a,c a x,x)) j =
        C.coord (a,c a (barPoint 1 (k,x) j),barPoint 1 (k,x) j) := by
    rw [C.step,(hB a).2 _ hx j]
  refine ⟨A,?_,?_⟩
  · rintro ⟨⟨⟨k,x⟩,hx⟩,j⟩ ⟨⟨⟨l,y⟩,hy⟩,j'⟩ he
    obtain ⟨a,v,hv,ex⟩ := hx
    obtain ⟨a',w,hw,ey⟩ := hy
    change C.coord (a,c a v,v) = x at ex
    change C.coord (a',c a' w,w) = y at ey
    subst x y
    simp only [points,step a k v hv,step a' l w hw,Equiv.apply_eq_iff_eq,
      Prod.mk.injEq] at he
    obtain ⟨rfl,_,he⟩ := he
    have eq := (hB a).1.1 (a₁ := (⟨(k,v),hv⟩,j)) (a₂ := (⟨(l,w),hw⟩,j')) he
    simp only [Prod.mk.injEq,Subtype.mk.injEq] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    rfl
  · ext z
    constructor
    · rintro ⟨⟨⟨⟨k,x⟩,hx⟩,j⟩,rfl⟩
      obtain ⟨a,v,hv,ex⟩ := hx
      change C.coord (a,c a v,v) = x at ex
      subst x
      simp only [points,step a k v hv,C.graph]
    · intro hz
      obtain ⟨⟨a,b,x⟩,rfl⟩ := C.coord.surjective z
      obtain ⟨⟨⟨⟨k,v⟩,hv⟩,j⟩,ex⟩ := (hB a).1.2 x
      change barPoint 1 (k,v) j = x at ex
      subst x
      rw [C.graph] at hz
      subst b
      exact ⟨(⟨(k,_),a,v,hv,rfl⟩,j),step a k v hv j⟩

theorem partition_iff : Partition d E ↔ ∀ a, ∃ B, Respects (c a) B :=
  ⟨read C,reconstruct C⟩


omit C in
/-- Construct the chart from a full transversal of the dilated lattice,
with origins chosen at the common position zero. -/
noncomputable def chartOfOrigins (o : α → β → Cell)
    (unique : Bijective (fun p : α × β × Cell => o p.1 p.2.1 + d • p.2.2))
    (graph : ∀ a b x, o a b + d • x ∈ E ↔ b = c a x) : Chart d E c where
  coord := Equiv.ofBijective _ unique
  graph := graph
  step := by
    intro a b k x j
    cases k <;> simp [Equiv.ofBijective_apply,barPoint,smul_add,Prod.ext_iff] <;> ring

end QuarterTurns.Read
