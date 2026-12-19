import QuarterTurns.Rigid

/-! Lattice frames and transport of individual closed squares. -/
namespace QuarterTurns.FourKey

def pose (k : ℕ) (t : Cell) : Motion where
  a := t.1
  b := t.2
  c := match k with | 0 => 1 | 1 => 0 | 2 => -1 | _ => 0
  s := match k with | 0 => 0 | 1 => 1 | 2 => 0 | _ => -1
  d := 1
  norm := by rcases k with _|_|_|k <;> norm_num
  sign := .inl rfl

def frame (k : ℕ) (t : Cell) := (pose k t).home

theorem rigid_frame (k : ℕ) (t : Cell) : Rigid (frame k t) := ⟨_,rfl⟩

theorem frame_formula (k : ℕ) (t : Cell) (z : Plane) :
    frame k t z = ((t.1 : ℝ) + (match k with
      | 0 => z.1 | 1 => -z.2 | 2 => -z.1 | _ => z.2),
      (t.2 : ℝ) + (match k with
      | 0 => z.2 | 1 => z.1 | 2 => -z.2 | _ => -z.1)) := by
  let c : ℝ := match k with | 0 => 1 | 1 => 0 | 2 => -1 | _ => 0
  let s : ℝ := match k with | 0 => 0 | 1 => 1 | 2 => 0 | _ => -1
  change ((t.1 : ℝ) + (↑(1 : ℤ) : ℝ)*(c*z.1-s*z.2), (t.2 : ℝ)+s*z.1+c*z.2) = _
  rcases k with _|_|_|k <;> simp [c,s]

theorem frame_pt (k : ℕ) (t p : Cell) :
    frame k t (pt p) = pt (t + turns k p) := by
  rw [frame_formula]
  rcases k with _|_|_|k <;> simp [pt,turns,J]

def Near (z w : Plane) := |z.1-w.1| ≤ 1/2 ∧ |z.2-w.2| ≤ 1/2

theorem frame_near (k : ℕ) (t : Cell) (z w : Plane) :
    Near (frame k t z) (frame k t w) ↔ Near z w := by
  rw [frame_formula,frame_formula]
  rcases k with _|_|_|k <;>
    simp [Near,neg_add_eq_sub,abs_sub_comm,and_comm]

theorem frame_solid (k : ℕ) (t : Cell) (s : Shape) (z : Plane) :
    z ∈ frame k t '' solid s ↔ ∃ p ∈ s, Near z (pt (t + turns k p)) := by
  obtain ⟨w,rfl⟩ := (frame k t).surjective z
  simp only [Homeomorph.image_eq_preimage_symm,Set.mem_preimage,Homeomorph.symm_apply_apply]
  simp only [← frame_pt,frame_near]
  rfl

def atKey (w : Cell) := frame 0 (scale w) '' solid tile

theorem orient (w : Cell) (k : ℕ) :
    frame k (scale w + adjust k) '' solid tile = atKey w := by
  ext z
  rw [atKey,frame_solid,frame_solid]
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨_,rotate_mem k hp,by simpa [turns,rotate,add_assoc] using e⟩
  · rintro ⟨q,hq,e⟩
    obtain ⟨p,hp,rfl⟩ := rotate_onto k hq
    exact ⟨p,hp,by simpa [turns,rotate,add_assoc] using e⟩

theorem split_solid (s : Shape) (z : Plane) :
    z ∈ solid (replace s) ↔ ∃ x ∈ s, z ∈ atKey x := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨x,hx,q,hq,rfl⟩ := (mem_replace _ _).mp hp
    exact ⟨x,hx,(frame_solid _ _ _ _).mpr ⟨q,hq,h⟩⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨p,hp,e⟩ := (frame_solid 0 _ tile z).mp h
    exact ⟨_,(mem_replace _ _).mpr ⟨x,hx,p,hp,rfl⟩,e⟩

theorem near_unique {z : Plane} {p q : Cell}
    (h : |z.1 - p.1| < 1/2 ∧ |z.2 - p.2| < 1/2) (e : Near z (pt q)) : p = q := by
  have aux {x : ℝ} {a b : ℤ} (ha : |x - a| < 1/2) (hb : |x - b| ≤ 1/2) : a = b := by
    have hh : (-1 : ℝ) < (a : ℝ)-b ∧ (a : ℝ)-b < 1 := by
      rw [abs_lt] at ha
      rw [abs_le] at hb
      constructor <;> linarith
    have hh' : -1 < a-b ∧ a-b < 1 := by exact_mod_cast hh
    omega
  exact Prod.ext (aux h.1 e.1) (aux h.2 e.2)

end QuarterTurns.FourKey
