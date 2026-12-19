import QuarterTurns.NeckAlignment

/-! Local alignment for an arbitrary real orthogonal motion.
The two rows are (d*c,-d*s) and (s,c), with d the determinant. -/
namespace QuarterTurns.FourKey
open Function

def Cardinal (c s : ℝ) :=
  ((c = 1 ∨ c = -1) ∧ s = 0) ∨ (c = 0 ∧ (s = 1 ∨ s = -1))

def OutsideWalls (x y : ℝ) :=
  |x-8| < 5/2 → |y-2| < 5/2 → |x-8| ≤ 1/2

private theorem span {c s : ℝ} (norm : c^2 + s^2 = 1)
    {u v u' v' : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    (hu' : |u'| ≤ 1/2) (hv' : |v'| ≤ 1/2) :
    |c*(u-u')+s*(v-v')| ≤ 3/2 := by
  have hc : |c| + |s| ≤ 3/2 := by
    have e : |c|^2 + |s|^2 = 1 := by rwa [sq_abs,sq_abs]
    nlinarith [sq_nonneg (|c|-|s|)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have eu : |u-u'| ≤ 1 := (abs_sub _ _).trans (by linarith)
  have ev : |v-v'| ≤ 1 := (abs_sub _ _).trans (by linarith)
  exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) eu)
    (mul_le_of_le_one_right (abs_nonneg _) ev)).trans hc

structure Motion where
  a : ℝ
  b : ℝ
  c : ℝ
  s : ℝ
  d : ℤ
  norm : c^2 + s^2 = 1
  sign : d = 1 ∨ d = -1

namespace Motion
variable (M : Motion)

def X (p : Cell) := M.a + M.d * (M.c * (p.1 : ℝ) - M.s * p.2)
def Y (p : Cell) := M.b + M.s * (p.1 : ℝ) + M.c * p.2

def Clear (x y : ℝ) :=
  OutsideWalls x y ∧ ∀ q ∈ tile, ¬ (|x - q.1| < 1/2 ∧ |y - q.2| < 1/2)

def ClearOfHost :=
  ∀ p ∈ tile, ∀ u v : ℝ, |u| ≤ 1/2 → |v| ≤ 1/2 →
    Clear (M.X p + M.d * (M.c*u - M.s*v)) (M.Y p + M.s*u + M.c*v)

def MeetsNeck (p : Cell) :=
  ∃ u v : ℝ, |u| ≤ 1/2 ∧ |v| ≤ 1/2 ∧
    |M.X p + M.d * (M.c*u - M.s*v) - 8| < 1/2 ∧
    |M.Y p + M.s*u + M.c*v - 2| < 1/4

theorem unit : |(M.d : ℝ)| = 1 := by
  rcases M.sign with h|h <;> norm_num [h]

theorem axes (free : M.ClearOfHost) {p : Cell} (hp : p ∈ tile) (hit : M.MeetsNeck p) :
    Cardinal M.c M.s ∧ |M.X p - 8| < 1 ∧ |M.Y p - 2| < 1 := by
  obtain ⟨i,j,hi,hj,hx,hy⟩ := hit
  have fits (u v : ℝ) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) :
      |M.X p + M.d * (M.c*u - M.s*v) - 8| ≤ 1/2 := by
    apply (free _ hp u v hu hv).1
    · have h := span (c := M.c) (s := -M.s) (by simpa using M.norm) hu hv hi hj
      have e : |(M.d : ℝ) * (M.c*(u-i) + -M.s*(v-j))| ≤ 3/2 := by
        rwa [abs_mul,M.unit,one_mul]
      rw [abs_le] at e
      rw [abs_lt] at hx ⊢
      constructor <;> linarith
    · have h := span (c := M.s) (s := M.c) (by rw [add_comm]; exact M.norm) hu hv hi hj
      rw [abs_le] at h
      rw [abs_lt] at hy ⊢
      constructor <;> linarith
  have ax : Cardinal M.c M.s := by
    have eq (u v : ℝ) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) :
        |(8 + M.d * (M.X p - 8)) + M.c*u + M.s*v - 8| ≤ 1/2 := by
      have e := fits u (-v) hu (by rwa [abs_neg])
      rcases M.sign with h|h <;> rw [h] at e ⊢ <;> norm_num at e ⊢ <;>
        rw [abs_le] at e ⊢ <;> constructor <;> linarith
    exact (strip M.norm eq).2
  refine ⟨ax,?_,?_⟩
  · have := fits 0 0 (by norm_num) (by norm_num)
    exact lt_of_le_of_lt (by simpa using this : |M.X p - 8| ≤ 1/2) (by norm_num)
  · rw [abs_lt] at hy ⊢
    rw [abs_le] at hi hj
    rcases ax with ⟨e|e,f⟩|⟨e,f|f⟩ <;> rw [e,f] at hy <;> constructor <;> linarith

theorem apart (free : M.ClearOfHost) (ax : Cardinal M.c M.s) :
    ∀ p ∈ tile, ∀ q ∈ tile, Apart (M.X p) (M.Y p) q := by
  intro p hp q hq overlap
  let x := ((q.1 : ℝ) - M.X p)/2
  let y := ((q.2 : ℝ) - M.Y p)/2
  obtain ⟨hx,hy⟩ := overlap
  rw [abs_lt] at hx hy
  have bx : |x| ≤ 1/2 := by rw [abs_le]; dsimp [x]; constructor <;> linarith
  have by' : |y| ≤ 1/2 := by rw [abs_le]; dsimp [y]; constructor <;> linarith
  let u := M.c * (M.d * x) + M.s * y
  let v := -M.s * (M.d * x) + M.c * y
  have b : |u| ≤ 1/2 ∧ |v| ≤ 1/2 := by
    simp only [one_div] at bx by'
    rcases ax with ⟨e|e,f⟩|⟨e,f|f⟩ <;> simp [u,v,e,f,abs_mul,M.unit,bx,by']
  have eq : M.d * (M.c*u - M.s*v) = x ∧ M.s*u + M.c*v = y := by
    rcases ax with ⟨e|e,f⟩|⟨e,f|f⟩ <;> rcases M.sign with h|h <;> simp [u,v,e,f,h]
  have no := (free p hp u v b.1 b.2).2 q hq
  rw [eq.1,add_assoc,eq.2] at no
  apply no
  simp only [abs_lt,x,y]
  constructor <;> constructor <;> linarith

theorem normal (ax : Cardinal M.c M.s) :
    ∃ k : ℕ, k < 4 ∧ ∃ a b : ℝ, ∀ p,
      M.X p = a + M.d * ((rotate k p).1 : ℝ) ∧ M.Y p = b + (rotate k p).2 := by
  rcases ax with ⟨e|e,f⟩|⟨e,f|f⟩
  · exact ⟨0,by decide,M.a,M.b,fun p => by simp [X,Y,e,f,rotate,adjust,turns]⟩
  · refine ⟨2,by decide,M.a-29*M.d,M.b-29,fun p => ?_⟩
    simp [X,Y,e,f,rotate,adjust,turns]
    constructor <;> ring
  · refine ⟨1,by decide,M.a-29*M.d,M.b,fun p => ?_⟩
    simp [X,Y,e,f,rotate,adjust,turns,J]; ring
  · refine ⟨3,by decide,M.a,M.b-29,fun p => ?_⟩
    simp [X,Y,e,f,rotate,adjust,turns,J]; ring

/-- The placed pixel centers are exactly the canonical neighbor, with
positive determinant. The guest may start with a real translation and
an arbitrary orthogonal matrix. -/
theorem rigidity (free : M.ClearOfHost) {p : Cell} (hp : p ∈ tile) (hit : M.MeetsNeck p) :
    M.d = 1 ∧ ∃ k : ℕ, k < 4 ∧ ∀ q,
      M.X q = ((rotate k q).1 : ℝ) ∧ M.Y q = -30 + (rotate k q).2 := by
  obtain ⟨ax,hx,hy⟩ := M.axes free hp hit
  obtain ⟨k,hk,a,b,eq⟩ := M.normal ax
  have sep : Separated M.d a b := by
    intro x h y hy'
    obtain ⟨u,hu,rfl⟩ := rotate_onto k h
    rw [← (eq u).1,← (eq u).2]
    exact M.apart free ax u hu y hy'
  rw [(eq p).1] at hx
  rw [(eq p).2] at hy
  obtain ⟨hd,rfl,rfl⟩ := aligned M.sign sep (rotate_mem k hp) hx hy
  refine ⟨hd,k,hk,fun q => ?_⟩
  simpa [hd] using eq q

end Motion
end QuarterTurns.FourKey
