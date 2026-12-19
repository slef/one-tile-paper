import QuarterTurns.Periodic

/-! Transporting respecting straight-bar tilings through the coordinate
changes in the decoder. Reflections can be chosen independently on the
two axes. The square period of the tiling is unchanged. -/
namespace QuarterTurns
open Function Lift Read Periodic

variable {Y Z : Type} {B : Set (Bool × Cell)} {n : ℤ}

theorem Read.Respects.factor {f : Cell → Y} {g : Cell → Z} (tile : Respects f B)
    (refines : ∀ x y, f x = f y → g x = g y) : Respects g B :=
  ⟨tile.1,fun p hp j => refines _ _ (tile.2 p hp j)⟩

structure Move where
  cell : Equiv.Perm Cell
  axis : Equiv.Perm Bool
  index : Bool → Equiv.Perm (Fin 3)
  act : ∀ k x j, cell (barPoint 1 (k,x) j) = barPoint 1 (axis k,cell x) (index k j)
  shift : ∀ x m v, ∃ w, cell (x+m • v) = cell x + (m : ℤ) • w

namespace Move
variable (M : Move)

def pull (B : Set (Bool × Cell)) : Set (Bool × Cell) :=
  {p | (M.axis p.1,M.cell p.2) ∈ B}

def entries (B : Set (Bool × Cell)) : Entries (M.pull B) ≃ Entries B where
  toFun := fun ⟨⟨⟨k,x⟩,h⟩,j⟩ => (⟨(M.axis k,M.cell x),h⟩,M.index k j)
  invFun := fun ⟨⟨⟨k,x⟩,h⟩,j⟩ =>
    (⟨(M.axis.symm k,M.cell.symm x),by simpa [pull]⟩,(M.index (M.axis.symm k)).symm j)
  left_inv := by rintro ⟨⟨⟨k,x⟩,h⟩,j⟩; simp
  right_inv := by rintro ⟨⟨⟨k,x⟩,h⟩,j⟩; simp

theorem respects {f : Cell → Y} {g : Cell → Z} (tile : Respects f B)
    (refines : ∀ x y, f (M.cell x) = f (M.cell y) → g x = g y) :
    Respects g (M.pull B) := by
  have eq : points 1 (M.pull B) = M.cell.symm ∘ points 1 B ∘ M.entries B := by
    funext p
    rcases p with ⟨⟨⟨k,x⟩,h⟩,j⟩
    exact M.cell.eq_symm_apply.mpr (M.act k x j)
  refine ⟨eq.symm ▸ M.cell.symm.bijective.comp (tile.1.comp (M.entries B).bijective),?_⟩
  rintro ⟨k,x⟩ h j
  apply refines
  rw [M.act]
  exact tile.2 _ h _

theorem repeats (h : Repeats n B) : Repeats n (M.pull B) := by
  intro k x v
  obtain ⟨w,hw⟩ := M.shift x n v
  simp only [pull,Set.mem_ofPred_eq,hw]
  exact h _ _ w

def swap : Move where
  cell := Equiv.prodComm _ _
  axis := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  index := fun _ => Equiv.refl _
  act := by rintro (_|_) ⟨x,y⟩ j <;> rfl
  shift := fun _ _ v => ⟨v.swap,rfl⟩

def sign (b : Bool) (x : ℤ) : ℤ := if b then -x else x

def line (b : Bool) (a : ℤ) : Equiv.Perm ℤ where
  toFun x := sign b (x-a)
  invFun x := sign b x+a
  left_inv := by intro x; cases b <;> simp [sign]
  right_inv := by intro x; cases b <;> simp [sign]

def order (b : Bool) : Equiv.Perm (Fin 3) :=
  if b then ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩ else Equiv.refl _

def signed (b c : Bool) (a d : ℤ) : Move where
  cell := Equiv.prodCongr (line b a) (line c d)
  axis := Equiv.refl _
  index := fun k => order (if k then c else b)
  act := by
    rintro k ⟨x,y⟩ j
    cases k <;> cases b <;> cases c <;>
      simp [line,order,barPoint,sign,Fin.rev,Prod.ext_iff] <;> omega
  shift := by
    rintro ⟨x,y⟩ m ⟨u,v⟩
    refine ⟨(sign b u,sign c v),?_⟩
    cases b <;> cases c <;> simp [line,sign,Prod.ext_iff] <;> constructor <;> ring

end Move
end QuarterTurns
