import QuarterTurns.FourKey

/-! A short local overlap certificate for the middle neck pixel.
After axis alignment, the possible orientations reduce to a translation
or a translation after reflection in a vertical line. -/
namespace QuarterTurns.FourKey

def has (p : Cell) : Bool := decide (pixel (residue p) = p)

theorem has_iff (p : Cell) : has p = true ↔ p ∈ tile := by
  rw [has,decide_eq_true_eq,mem_tile]
  constructor
  · exact fun h => ⟨_,bounded p,h⟩
  · rintro ⟨q,hq,rfl⟩
    have e : residue (pixel q) = q := by
      simpa [show scale 0 = 0 by simp [scale,Prod.ext_iff]] using (unique 0 hq).1
    rw [e]

def check (p : Cell) : Bool :=
  has (p + (-1,0)) || has (p + (1,0)) ||
    ((has (p + (0,6)) || has (p + (1,2)) || decide (p = (8,32))) &&
     (has (p + (3,5)) || has (p + (3,2))))

set_option maxHeartbeats 2400000 in
theorem checked : tile.all check = true := by decide +kernel

theorem certificate (p : Cell) (h : p ∈ tile)
    (left : p + (-1,0) ∉ tile) (right : p + (1,0) ∉ tile) :
    (p + (0,6) ∈ tile ∨ p + (1,2) ∈ tile ∨ p = (8,32)) ∧
    (p + (3,5) ∈ tile ∨ p + (3,2) ∈ tile) := by
  have hc := List.all_eq_true.mp checked p h
  simpa only [check,Bool.or_eq_true,Bool.and_eq_true,has_iff,decide_eq_true_eq,left,right,
    false_or,or_assoc] using hc

theorem wall :
    (7,2) ∈ tile ∧ (9,2) ∈ tile ∧ (8,8) ∈ tile ∧ (9,4) ∈ tile ∧
    (5,7) ∈ tile ∧ (5,4) ∈ tile ∧ (8,37) ∈ tile ∧ (9,35) ∈ tile ∧ (8,2) ∉ tile := by
  simp only [← has_iff]
  decide

/-- Only one guest pixel can cover the middle neck, and its copy
must have the same handedness as the host. -/
theorem recognized {p : Cell} {d : ℤ} (h : p ∈ tile) (sign : d = 1 ∨ d = -1)
    (avoid : ∀ i j : ℤ, (8+d*i,2+j) ∈ tile → p + (i,j) ∉ tile) :
    d = 1 ∧ p = (8,32) := by
  obtain ⟨a,b,c,e,f,g,_⟩ := wall
  rcases sign with rfl|rfl
  · have hh := (certificate p h (avoid (-1) 0 a) (avoid 1 0 b)).1
    exact ⟨rfl,(hh.resolve_left (avoid 0 6 c)).resolve_left (avoid 1 2 e)⟩
  · have hh := (certificate p h (avoid (-1) 0 b) (avoid 1 0 a)).2
    exact (hh.elim (avoid 3 5 f) (avoid 3 2 g)).elim

end QuarterTurns.FourKey
