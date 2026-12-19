import QuarterTurns.Neck

/-! Local forcing propagates to a common grid for a lattice tiling
that allows both handednesses. -/
namespace QuarterTurns.FourKey
open Function

def mirror (b : Bool) (x : Cell) : Cell := if b then (29-x.1,x.2) else x

def linear (b : Bool) (x : Cell) : Cell := if b then (-x.1,x.2) else x

abbrev Key := Bool × Cell
def hit (r : Key) (z : Cell) := ∃ x ∈ tile, r.2 + mirror r.1 x = z
def Layout (P : Set Key) := ∀ z, ∃! r, r ∈ P ∧ hit r z

variable {P : Set Key}

theorem bottom (h : Layout P) (a : Cell) (ha : (false,a) ∈ P) :
    (false,a+(0,-30)) ∈ P := by
  obtain ⟨⟨b,t⟩,⟨ht,p,hp,eq⟩,hu⟩ := h (a+(8,2))
  change t + mirror b p = a + (8,2) at eq
  have ne : (false,a) ≠ (b,t) := by
    rintro hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    have ep : p = (8,2) := add_left_cancel eq
    exact wall.2.2.2.2.2.2.2.2 (ep ▸ hp)
  let d : ℤ := if b then -1 else 1
  have avoid (i j : ℤ) (hw : (8+d*i,2+j) ∈ tile) (hv : p+(i,j) ∈ tile) : False := by
    let z := a+(8+d*i,2+j)
    have ez : t + mirror b (p+(i,j)) = z := by
      cases b <;> simp [z,d,mirror,Prod.ext_iff] at eq ⊢ <;> omega
    exact ne ((h z).unique ⟨ha,_,hw,rfl⟩ ⟨ht,_,hv,ez⟩)
  obtain ⟨hd,rfl⟩ := recognized hp (d := d) (by cases b <;> simp [d]) avoid
  have hb : b = false := by cases b <;> simp [d] at hd ⊢
  subst b
  have et : t = a + (0,-30) := by
    simp [mirror,Prod.ext_iff] at eq ⊢; omega
  rwa [← et]

def spinKey (r : Key) : Key := (r.1,J r.2)

theorem spin_hit (r : Key) (z : Cell) : hit (spinKey r) (turn z) ↔ hit r z := by
  let k := if r.1 then 3 else 1
  have eq (x) : (spinKey r).2 + mirror (spinKey r).1 (rotate k x) =
      turn (r.2 + mirror r.1 x) := by
    cases h : r.1 <;> simp [spinKey,k,h,mirror,rotate,adjust,turns,J,turn,Prod.ext_iff] <;> omega
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨q,hq,rfl⟩ := rotate_onto k hp
    rw [eq] at e
    exact ⟨q,hq,by simpa [turn,Prod.ext_iff,and_comm] using e⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,rotate_mem k hq,eq q⟩

theorem spin_layout (h : Layout P) : Layout (spinKey '' P) := by
  intro z
  let x : Cell := (z.2,29-z.1)
  have ex : turn x = z := by simp [turn,x]
  rw [← ex]
  obtain ⟨r,⟨hr,hit'⟩,uniq⟩ := h x
  refine ⟨_,⟨⟨_,hr,rfl⟩,(spin_hit _ _).mpr hit'⟩,?_⟩
  rintro _ ⟨⟨u,hu,rfl⟩,e⟩
  exact congrArg spinKey (uniq _ ⟨hu,(spin_hit _ _).mp e⟩)

def Step (v : Cell) := ∀ {P : Set Key}, Layout P → ∀ a, (false,a) ∈ P → (false,a+v) ∈ P

theorem Step.back {v : Cell} (step : Step v) : Step (v.2,-v.1) := by
  intro P h a ha
  have e : (false,J a) ∈ spinKey '' P := ⟨_,ha,rfl⟩
  obtain ⟨⟨b,t⟩,ht,eq⟩ := step (spin_layout h) _ e
  have he : (b,t) = (false,a+(v.2,-v.1)) := by
    simp [spinKey,J,Prod.ext_iff] at eq ⊢
    exact ⟨eq.1,by omega,by omega⟩
  exact he ▸ ht

theorem grid (h : Layout P) {a : Cell} (ha : (false,a) ∈ P) (u : Cell) :
    (false,a + scale u) ∈ P := by
  have down : Step (0,-30) := fun h => bottom h
  have left : Step (-30,0) := down.back
  have up : Step (0,30) := left.back
  have right : Step (30,0) := up.back
  have line (x : ℤ) : (false,a + scale (x,0)) ∈ P := by
    induction x using Int.induction_on with
    | zero => rw [show scale (0,0) = 0 by rfl, add_zero]; exact ha
    | succ i ih => simpa [scale,Prod.ext_iff,mul_add,add_assoc] using right h _ ih
    | pred i ih => simpa [scale,Prod.ext_iff,mul_add,sub_eq_add_neg,add_assoc] using left h _ ih
  rcases u with ⟨x,y⟩
  induction y using Int.induction_on with
  | zero => exact line x
  | succ i ih => simpa [scale,Prod.ext_iff,mul_add,add_assoc] using up h _ ih
  | pred i ih => simpa [scale,Prod.ext_iff,mul_add,sub_eq_add_neg,add_assoc] using down h _ ih

end QuarterTurns.FourKey
