import QuarterTurns.Problem

/-! The 30 by 30 replacement from Section 6 of slop.texlish.
Each pixel of the base square moves by a multiple of 30. -/
namespace QuarterTurns.FourKey
open Function LeanTrominoes.Computability

def cut (x y : ℤ) : ℤ :=
  if (x = 8 ∧ 0 ≤ y ∧ y ≤ 4) ∨ (8 ≤ x ∧ x ≤ 11 ∧ 5 ≤ y ∧ y ≤ 7) then 1 else 0

def jump (p : Cell) : Cell :=
  (cut (29-p.2) p.1 - cut p.2 (29-p.1),cut p.1 p.2 - cut (29-p.1) (29-p.2))

def inside (p : Cell) := 0 ≤ p.1 ∧ p.1 < 30 ∧ 0 ≤ p.2 ∧ p.2 < 30

def square : Shape := (List.range 30).flatMap fun (i : ℕ) =>
  (List.range 30).map fun (j : ℕ) => ((i : ℤ),(j : ℤ))

def scale (x : Cell) : Cell := (30*x.1,30*x.2)
def pixel (p : Cell) := p + scale (jump p)
def tile : Shape := square.map pixel

def turn (p : Cell) : Cell := (29-p.2,p.1)

theorem mem_square (p : Cell) : p ∈ square ↔ inside p := by
  rcases p with ⟨x,y⟩
  simp only [square,List.mem_flatMap,List.mem_map,Prod.mk.injEq,inside]
  constructor
  · rintro ⟨i,hi,j,hj,rfl,rfl⟩
    have hi0 := List.mem_range.mp hi
    have := List.mem_range.mp hj
    omega
  · intro h
    exact ⟨x.toNat,List.mem_range.mpr (by omega),y.toNat,List.mem_range.mpr (by omega),by omega,by omega⟩

theorem mem_tile (z : Cell) : z ∈ tile ↔ ∃ p, inside p ∧ pixel p = z := by
  simp only [tile,List.mem_map,mem_square]

theorem jump_turn (p : Cell) : jump (turn p) = J (jump p) := by
  simp [jump,turn,J]

theorem pixel_turn (p : Cell) : pixel (turn p) = turn (pixel p) := by
  simp only [pixel,jump_turn]
  simp [turn,J,scale,Prod.ext_iff]; omega

theorem quarter (z : Cell) (h : z ∈ tile) : turn z ∈ tile := by
  obtain ⟨p,hp,rfl⟩ := (mem_tile z).mp h
  exact (mem_tile _).mpr ⟨turn p,by simp [inside,turn] at hp ⊢; omega,pixel_turn p⟩

def residue (z : Cell) : Cell := (z.1 % 30,z.2 % 30)
def index (z : Cell) : Cell := (z.1 / 30,z.2 / 30) - jump (residue z)

theorem split (z : Cell) : z = scale (index z) + pixel (residue z) := by
  simp only [index,pixel,scale,Prod.fst_sub,Prod.snd_sub,Prod.ext_iff]
  generalize jump (residue z) = d
  simp [residue]; omega

theorem bounded (z : Cell) : inside (residue z) := by
  simp only [residue,inside]; omega

theorem unique (u : Cell) {p : Cell} (hp : inside p) :
    residue (scale u + pixel p) = p ∧ index (scale u + pixel p) = u := by
  have hr : residue (scale u + pixel p) = p := by
    simp [inside] at hp
    simp [residue,scale,pixel,Prod.ext_iff]; omega
  refine ⟨hr,?_⟩
  have h := split (scale u + pixel p)
  rw [hr] at h
  have he := add_right_cancel h
  generalize index (scale u + pixel p) = v at he ⊢
  simp [scale,Prod.ext_iff] at he ⊢; omega

theorem fundamental (z : Cell) (u : Cell) :
    (∃ p ∈ tile, scale u + p = z) ↔ u = index z := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (mem_tile _).mp hq
    exact (unique u hp).2.symm
  · rintro rfl
    exact ⟨_,(mem_tile _).mpr ⟨_,bounded z,rfl⟩,(split z).symm⟩


theorem area : tile.toFinset.card = 900 := by
  let I := Finset.Ico (0 : ℤ) 30
  have eq : square.toFinset = I ×ˢ I := by
    ext p
    simp [mem_square,I,inside,and_assoc]
  have hi : Set.InjOn pixel (↑square.toFinset : Set Cell) := by
    intro x hx y hy e
    have same (u : Cell) (h : u ∈ square.toFinset) : residue (pixel u) = u := by
      have hh := (mem_square u).mp (List.mem_toFinset.mp h)
      simpa [show scale 0 = 0 by simp [scale,Prod.ext_iff]] using (unique 0 hh).1
    exact (same x hx).symm.trans ((congrArg residue e).trans (same y hy))
  have image : tile.toFinset = square.toFinset.image pixel := by
    ext z
    simp [tile]
  rw [image,Finset.card_image_iff.mpr hi,eq,Finset.card_product]
  simp [I]

def replace (s : Shape) : Shape :=
  s.flatMap fun x => tile.map fun p => scale x + p

theorem replace_pr : Primrec replace := by
  have mul : Primrec scale :=
    (int_multiply_primrec.comp (Primrec.const 30) Primrec.fst).pair
      (int_multiply_primrec.comp (Primrec.const 30) Primrec.snd)
  apply Primrec.list_flatMap Primrec.id
  apply Primrec.list_map (Primrec.const tile)
  exact cell_add_primrec.comp (mul.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

theorem mem_replace (s : Shape) (z : Cell) :
    z ∈ replace s ↔ ∃ x ∈ s, ∃ p ∈ tile, scale x + p = z := by
  simp only [replace,List.mem_flatMap,List.mem_map]

theorem central {s : Shape} {c : Cell} (symm : ∀ x, c-x ∈ s ↔ x ∈ s) (z : Cell) :
    scale c + (29,29) - z ∈ replace s ↔ z ∈ replace s := by
  have aux (w : Cell) (h : w ∈ replace s) : scale c + (29,29) - w ∈ replace s := by
    obtain ⟨x,hx,p,hp,rfl⟩ := (mem_replace _ _).mp h
    refine (mem_replace _ _).mpr ⟨c-x,(symm x).mpr hx,_,quarter _ (quarter _ hp),?_⟩
    simp [scale,turn,Prod.ext_iff]; omega
  exact ⟨fun h => by simpa using aux _ h,aux z⟩

def adjust (k : ℕ) : Cell :=
  match k with
  | 0 => 0
  | 1 => (29,0)
  | 2 => (29,29)
  | _ => (0,29)

def rotate (k : ℕ) (p : Cell) := adjust k + turns k p

theorem rotate_mem (k : ℕ) {p : Cell} (hp : p ∈ tile) : rotate k p ∈ tile := by
  have one := quarter _ hp
  have two := quarter _ one
  have three := quarter _ two
  match k with
  | 0 => simpa [rotate,adjust,turns] using hp
  | 1 => simpa [rotate,adjust,turns,turn,J,sub_eq_add_neg] using one
  | 2 =>
    rw [show rotate 2 p = turn (turn p) by simp [rotate,adjust,turns,turn,Prod.ext_iff]; omega]
    exact two
  | k+3 => simpa [rotate,adjust,turns,turn,J,sub_eq_add_neg] using three

theorem rotate_onto (k : ℕ) {q : Cell} (hq : q ∈ tile) :
    ∃ p ∈ tile, rotate k p = q := by
  refine ⟨_,rotate_mem k (rotate_mem k (rotate_mem k hq)),?_⟩
  rcases k with _|_|_|k
  all_goals simp [rotate,adjust,turns,J,Prod.ext_iff]

def place (p : ℕ × Cell) : ℕ × Cell := (p.1,scale p.2 + adjust p.1)

theorem identity (k : ℕ) (t x p : Cell) :
    scale t + adjust k + turns k (scale x + p) =
      scale (t + turns k x) + rotate k p := by
  rcases k with _|_|_|k
  all_goals simp [rotate,adjust,turns,J,scale,Prod.ext_iff]
  all_goals omega

theorem covers (s : Shape) (p : ℕ × Cell) (z : Cell) :
    Covers (replace s) (place p) z ↔ Covers s p (index z) := by
  constructor
  · rintro ⟨hk,q,hq,eq⟩
    obtain ⟨x,hx,a,ha,rfl⟩ := (mem_replace _ _).mp hq
    refine ⟨hk,x,hx,(fundamental z _).mp ⟨_,rotate_mem p.1 ha,?_⟩⟩
    exact (identity p.1 p.2 x a).symm.trans eq
  · rintro ⟨hk,x,hx,eq⟩
    obtain ⟨q,hq,he⟩ := (fundamental z _).mpr eq
    obtain ⟨a,ha,rfl⟩ := rotate_onto p.1 hq
    exact ⟨hk,_,(mem_replace _ _).mpr ⟨_,hx,_,ha,rfl⟩,(identity p.1 p.2 x a).trans he⟩

theorem lift {s : Shape} (h : Tiles s) : Tiles (replace s) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨place '' P,fun z => ?_⟩
  obtain ⟨p,⟨hp,hc⟩,hu⟩ := hP (index z)
  refine ⟨_,⟨⟨_,hp,rfl⟩,(covers _ _ _).mpr hc⟩,?_⟩
  rintro _ ⟨⟨q,hq,rfl⟩,hc⟩
  exact congrArg place (hu _ ⟨hq,(covers _ _ _).mp hc⟩)

end QuarterTurns.FourKey
