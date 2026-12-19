import QuarterTurns.Neck
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local rigidity with real translations. A strict coordinate error
less than one is enough for the integer overlap certificate. -/
namespace QuarterTurns.FourKey

/-- Two axis-aligned open unit squares overlap exactly when both
coordinates of their center difference have absolute value below one. -/
def Apart (x y : ℝ) (q : Cell) :=
  ¬ (|x - q.1| < 1 ∧ |y - q.2| < 1)

def Separated (d : ℤ) (a b : ℝ) :=
  ∀ p ∈ tile, ∀ q ∈ tile, Apart (a + d * (p.1 : ℝ)) (b + p.2) q

theorem aligned {d : ℤ} {a b : ℝ} (sg : d = 1 ∨ d = -1)
    (sep : Separated d a b) {p : Cell} (hp : p ∈ tile)
    (hx : |a + d * (p.1 : ℝ) - 8| < 1) (hy : |b + p.2 - 2| < 1) :
    d = 1 ∧ a = 0 ∧ b = -30 := by
  have avoid (i j : ℤ) (wall : (8+d*i,2+j) ∈ tile) (key : p + (i,j) ∈ tile) : False := by
    apply sep _ key _ wall
    constructor
    · convert hx using 2
      simp only [Prod.fst_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
      ring
    · convert hy using 2
      simp only [Prod.snd_add,Int.cast_add,Int.cast_ofNat]
      ring
  obtain ⟨rfl,rfl⟩ := recognized hp sg avoid
  obtain ⟨left,right,top,bottom,_,_,upper,lower,_⟩ := wall
  have l := sep _ hp _ left
  have r := sep _ hp _ right
  have u := sep _ upper _ top
  have v := sep _ lower _ bottom
  simp only [Apart,abs_lt,Int.cast_ofNat,Int.cast_one,one_mul] at l r u v hx hy
  have ax : a = 0 := by
    rcases lt_trichotomy a 0 with h|h|h
    · exact (l (by constructor <;> constructor <;> linarith)).elim
    · exact h
    · exact (r (by constructor <;> constructor <;> linarith)).elim
  refine ⟨rfl,ax,?_⟩
  rcases lt_trichotomy b (-30) with h|h|h
  · exact (v (by constructor <;> constructor <;> linarith)).elim
  · exact h
  · exact (u (by constructor <;> constructor <;> linarith)).elim

/-- A unit square with transverse row (a,b) fits into the neck only
when that row is a signed coordinate vector. -/
theorem strip {a b x : ℝ} (norm : a^2 + b^2 = 1)
    (fits : ∀ u v : ℝ, |u| ≤ 1/2 → |v| ≤ 1/2 → |x + a*u + b*v - 8| ≤ 1/2) :
    x = 8 ∧ ((a = 1 ∨ a = -1) ∧ b = 0 ∨ a = 0 ∧ (b = 1 ∨ b = -1)) := by
  have extreme (t : ℝ) : ∃ u : ℝ, |u| ≤ 1/2 ∧ t*u = |t|/2 := by
    rcases le_total 0 t with ht|ht
    · exact ⟨1/2,by norm_num,by rw [abs_of_nonneg ht]; ring⟩
    · exact ⟨-(1/2),by norm_num,by rw [abs_of_nonpos ht]; ring⟩
  obtain ⟨u,hu,eu⟩ := extreme a
  obtain ⟨v,hv,ev⟩ := extreme b
  have lo := (abs_le.mp (fits (-u) (-v) (by rwa [abs_neg]) (by rwa [abs_neg]))).1
  have hi := (abs_le.mp (fits u v hu hv)).2
  rw [mul_neg,mul_neg,eu,ev] at lo
  rw [eu,ev] at hi
  have bound : |a| + |b| ≤ 1 := by linarith
  have prod : |a| * |b| = 0 := by
    have e : |a|^2 + |b|^2 = 1 := by rwa [sq_abs,sq_abs]
    have h := mul_nonneg (sub_nonneg.mpr bound) (by linarith [abs_nonneg a,abs_nonneg b] : 0 ≤ 1 + (|a| + |b|))
    nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  rcases mul_eq_zero.mp prod with ha|hb
  · have az := abs_eq_zero.mp ha
    have eb : b = 1 ∨ b = -1 := by
      simpa only [mul_eq_zero,sub_eq_zero] using
        (show (b-1)*(b- -1) = 0 by rw [az] at norm; nlinarith)
    refine ⟨?_,.inr ⟨az,eb⟩⟩
    rcases eb with rfl|rfl <;> norm_num [az] at lo hi <;> linarith
  · have bz := abs_eq_zero.mp hb
    have ea : a = 1 ∨ a = -1 := by
      simpa only [mul_eq_zero,sub_eq_zero] using
        (show (a-1)*(a- -1) = 0 by rw [bz] at norm; nlinarith)
    refine ⟨?_,.inl ⟨ea,bz⟩⟩
    rcases ea with rfl|rfl <;> norm_num [bz] at lo hi <;> linarith

end QuarterTurns.FourKey
