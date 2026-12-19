import QuarterTurns.RealRecovery
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lebesgue-almost-everywhere tilings by arbitrary orthogonal motions,
with any restriction that admits lattice translations and quarter-turns. -/
namespace QuarterTurns.FourKey
open MeasureTheory LeanTrominoes.Computability

def PlaneTiles (allowed : Set Frame) (s : Shape) :=
  ∃ P : Set Frame, (∀ f ∈ P, Rigid f ∧ f ∈ allowed) ∧
    ∀ᵐ z : Plane, z ∈ good s P

def AdmitsGrid (allowed : Set Frame) :=
  ∀ k : ℕ, k < 4 → ∀ t : Cell, frame k t ∈ allowed

theorem ae_round : ∀ᵐ x : ℝ, ∃ n : ℤ, |x - n| < 1/2 := by
  have ae : ∀ᵐ x : ℝ, ∀ n : ℤ, x ≠ (n : ℝ) - 1/2 :=
    ae_all_iff.mpr fun _ => Measure.ae_ne _ _
  filter_upwards [ae] with x hx
  let n := ⌊x+1/2⌋
  have lo : (n : ℝ) ≤ x+1/2 := Int.floor_le _
  have hi : x+1/2 < (n : ℝ)+1 := Int.lt_floor_add_one _
  have lt := lt_of_le_of_ne (show (n : ℝ)-1/2 ≤ x by linarith) (hx n).symm
  exact ⟨n,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem ae_cell : ∀ᵐ z : Plane, ∃ p : Cell, |z.1-p.1| < 1/2 ∧ |z.2-p.2| < 1/2 := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_round,
    Measure.quasiMeasurePreserving_snd.ae ae_round] with z hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨(i,j),hi,hj⟩

theorem thicken {s : Shape} {allowed : Set Frame} (adm : AdmitsGrid allowed)
    (h : Tiles s) : PlaneTiles allowed s := by
  obtain ⟨Q,hQ⟩ := h
  let F (p : ℕ × Cell) := frame p.1 p.2
  let P := F '' {p | p ∈ Q ∧ p.1 < 4}
  refine ⟨P,?_,?_⟩
  · rintro _ ⟨p,⟨_,hk⟩,rfl⟩
    exact ⟨rigid_frame _ _,adm _ hk _⟩
  filter_upwards [ae_cell] with z hz
  obtain ⟨w,hw⟩ := hz
  obtain ⟨p,⟨hp,hk,x,hx,he⟩,hu⟩ := hQ w
  refine ⟨F p,⟨⟨p,⟨hp,hk⟩,rfl⟩,(frame_solid _ _ _ _).mpr ⟨x,hx,?_⟩⟩,?_⟩
  · rw [he]
    exact ⟨hw.1.le,hw.2.le⟩
  rintro _ ⟨⟨q,⟨hq,hl⟩,rfl⟩,hh⟩
  obtain ⟨y,hy,eq⟩ := (frame_solid _ _ _ _).mp hh
  exact congrArg F (hu q ⟨hq,hl,y,hy,(near_unique hw eq).symm⟩)

theorem euclidean {allowed : Set Frame} (adm : AdmitsGrid allowed) (s : Shape) :
    Tiles s ↔ PlaneTiles allowed (replace s) := by
  refine ⟨fun h => thicken adm (lift h),?_⟩
  rintro ⟨P,hP,h⟩
  exact recover_dense (fun f hf => (hP f hf).1) (Measure.dense_of_ae h)

theorem plane_reduction {allowed : Set Frame} (adm : AdmitsGrid allowed) :
    Tiles ≤₀ PlaneTiles allowed := ⟨replace,replace_pr.to_comp,euclidean adm⟩

theorem all_motions : Tiles ≤₀ PlaneTiles Set.univ :=
  plane_reduction fun _ _ _ => Set.mem_univ _


def properFrames : Set Frame := {f | ∃ M : Motion, M.d = 1 ∧ f = M.home}

theorem proper_motions : Tiles ≤₀ PlaneTiles properFrames :=
  plane_reduction fun k _ t => ⟨pose k t,rfl,rfl⟩

/-- An affine map whose two columns are orthonormal has the parametrization
used here. Its orientation sign is exactly the determinant. -/
theorem orthogonal {a b u v s c : ℝ} (col₁ : u^2+s^2 = 1) (col₂ : v^2+c^2 = 1)
    (perp : u*v+s*c = 0) :
    ∃ M : Motion, (M.d : ℝ) = u*c-v*s ∧
      ∀ z : Plane, M.home z = (a+u*z.1+v*z.2,b+s*z.1+c*z.2) := by
  let d := u*c-v*s
  have sq : d^2 = 1 := by
    unfold d
    linear_combination (v^2+c^2)*col₁ + col₂ - (u*v+s*c)*perp
  have e : d*c = u := by unfold d; linear_combination u*col₂ - v*perp
  have f : -d*s = v := by unfold d; linear_combination v*col₁ - u*perp
  have norm : c^2+s^2 = 1 := by
    rw [← e,mul_pow,sq,one_mul] at col₁
    exact col₁
  have sign : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ (t : ℝ) = d := by
    rcases mul_eq_zero.mp (show (d-1)*(d+1) = 0 by nlinarith) with h|h
    · exact ⟨1,.inl rfl,by push_cast; linarith⟩
    · exact ⟨-1,.inr rfl,by push_cast; linarith⟩
  obtain ⟨t,sg,eq⟩ := sign
  refine ⟨⟨a,b,c,s,t,norm,sg⟩,eq,fun z => ?_⟩
  change (a+t*(c*z.1-s*z.2),b+s*z.1+c*z.2) = _
  rw [eq,← e,← f]
  congr 1
  ring

end QuarterTurns.FourKey
