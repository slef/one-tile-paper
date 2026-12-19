import QuarterTurns.Grid

/-! The two input bits of a bar vertex admit a common respecting tiling.
Use a grid of parallel triples aligned with the prescribed bar. Its
period is a multiple of three, so the grid aligns with every translate. -/
namespace QuarterTurns.BarVertex
open LeanTrominoes.PeriodicTrominoPrefill (repeatOffset)
open Triples Source Rectangles Grid Lift Read
variable {N : ℕ}

def aligned (c x : ℤ) := x ≡ c [ZMOD 3]

theorem grid (c : ℤ) : Layout (fun _ => True) (aligned c) where
  cover := by
    intro x
    rw [cover_iff]
    change True ↔ (x+1)%3 = c%3 ∨ x%3 = c%3 ∨ (x-1)%3 = c%3
    rw [true_iff]
    have e : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases e with e|e|e <;> omega
  unique := separated (by decide : 3 ≤ 3) (h := (c : ZMod 3))
    (fun x hx => (ZMod.intCast_eq_intCast_iff x c _).mpr hx)

def block (N : ℕ) (c x : ℤ) :=
  ∃ j, x ≡ atIndex c j [ZMOD (N : ℤ)]

theorem whole (div : 3 ∣ N) {i c : ℤ} (h : aligned c i) (j : Fin 3) :
    block N c (atIndex i j) ↔ i ≡ c [ZMOD (N : ℤ)] := by
  constructor
  · rintro ⟨k,e⟩
    have d : (3 : ℤ) ∣ N := by exact_mod_cast div
    have small : atIndex i j ≡ atIndex c k [ZMOD 3] := e.of_dvd d
    have eq : j = k := by
      change i%3 = c%3 at h
      change (i + (j.val : ℤ) - 1)%3 = (c + (k.val : ℤ) - 1)%3 at small
      apply Fin.ext
      omega
    subst k
    simp only [Int.modEq_iff_dvd,atIndex,sub_sub_sub_cancel_right,
      add_sub_add_right_eq_sub] at e ⊢
    exact e
  · intro e
    exact ⟨j,(e.add_right _).sub_right _⟩

theorem parallel (div : 3 ∣ N) (c : ℤ) {Y : Type} (f : Cell → Y)
    (same : ∀ i j y, (block N c i ↔ block N c j) → f (i,y) = f (j,y)) :
    ∃ B, Respects f B := by
  refine ⟨_,(grid c).tile,?_⟩
  rintro ⟨b,i,y⟩ h j
  cases b
  · rw [at_h]
    apply same
    have e : aligned c i := h
    exact (whole div e j).trans (by simpa [atIndex] using (whole div e 1).symm)
  · exact (show ¬ True ∧ y % 3 = 1 from h).1.elim trivial

def pair (N : ℕ) (l : Shape) (z : Cell) :=
  (column l (z.1 : ZMod N),Grid.row l (z.2 : ZMod N))

theorem footprint (i : Input) (k : Cell) (p : Piece) (z : Cell) :
    z ∈ Rectangles.row i k p ↔
      ∃ j, repeatOffset i k + barPoint 1 (center p) j = z := by
  rw [point]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨j,rfl⟩ := (member p x).mp hx
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,(member p _).mpr ⟨j,rfl⟩,rfl⟩

theorem along_x (i : Input) (k : Cell) (p : Piece) (h : (center p).1 = false) (x : ℤ) :
    column (Rectangles.row i k p) (x : ZMod N) ↔
      block N ((repeatOffset i k).1 + (center p).2.1) x := by
  have eq (j : Fin 3) : (repeatOffset i k + barPoint 1 (center p) j).1 =
      atIndex ((repeatOffset i k).1 + (center p).2.1) j := by
    simp [barPoint,h,atIndex]; omega
  simp only [column,footprint,ZMod.intCast_eq_intCast_iff,block]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,e⟩
    exact ⟨j,by rwa [← eq]⟩
  · rintro ⟨j,e⟩
    exact ⟨_,⟨j,rfl⟩,by rwa [eq]⟩

theorem along_y (i : Input) (k : Cell) (p : Piece) (h : (center p).1 = true) (x : ℤ) :
    Grid.row (Rectangles.row i k p) (x : ZMod N) ↔
      block N ((repeatOffset i k).2 + (center p).2.2) x := by
  have eq (j : Fin 3) : (repeatOffset i k + barPoint 1 (center p) j).2 =
      atIndex ((repeatOffset i k).2 + (center p).2.2) j := by
    simp [barPoint,h,atIndex]; omega
  simp only [Grid.row,footprint,ZMod.intCast_eq_intCast_iff,block]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,e⟩
    exact ⟨j,by rwa [← eq]⟩
  · rintro ⟨j,e⟩
    exact ⟨_,⟨j,rfl⟩,by rwa [eq]⟩

theorem tiling {i : Input} (h : Legal i) (t : Rows (rows i)) :
    ∃ B, Respects (pair (period i) t.val) B := by
  obtain ⟨a,_,b,_,p,_,e⟩ := (mem_rows i t.val).mp t.property
  let k := Certificate.residue a b
  rw [← e]
  cases dir : (center p).1
  · apply parallel (size h).2 ((repeatOffset i k).1 + (center p).2.1)
    intro x u y eq
    exact Prod.ext (propext ((along_x _ k p dir x).trans (eq.trans (along_x _ k p dir u).symm))) rfl
  · let f := pair (period i) (Rectangles.row i k p)
    have tr : ∃ B, Respects (fun z => f z.swap) B := by
      apply parallel (size h).2 ((repeatOffset i k).2 + (center p).2.2)
      intro x u y eq
      exact Prod.ext rfl (propext ((along_y _ k p dir x).trans (eq.trans (along_y _ k p dir u).symm)))
    obtain ⟨B,hB⟩ := tr
    exact ⟨_,Move.swap.respects hB (fun _ _ he => he)⟩

end QuarterTurns.BarVertex
