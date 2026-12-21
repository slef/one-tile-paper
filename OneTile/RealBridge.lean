import OneTile.Promise
import OneTile.RealPeriodicity
import OneTile.GridSnap
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Euclidean Bridge Helpers

Connects the minimal Euclidean definitions in `OneTile.Abstract` (`RealPoint`,
`Solid`, `Motion`, `RealPlacements`, `IsRealTiling`, `RealTiles`,
`IsRealPeriod`, `RealFullyPeriodic`, `TranslationInvariant`) to
`OneTile.Euclidean`, `OneTile.RealPeriodicity`, and `OneTile.GridSnap`,
without importing `OneTile.Hardness`.
-/

namespace OneTile.RealBridge

open OneTile

abbrev AbsPoint := ℤ × ℤ
abbrev AbsPrototile := List AbsPoint
abbrev AbsRealPoint := EuclideanSpace ℝ (Fin 2)

def AbsToReal : AbsPoint → AbsRealPoint := fun (x, y) => !₂[x, y]

def AbsSolid (P : AbsPrototile) : Set AbsRealPoint :=
  {q | ∃ p ∈ P, ∀ i, AbsToReal p i ≤ q i ∧ q i ≤ AbsToReal p i + 1}

abbrev AbsMotion := AbsRealPoint ≃ᵃⁱ[ℝ] AbsRealPoint

def AbsRealPlacements (P : AbsPrototile) (motions : Set AbsMotion) : Set (Set AbsRealPoint) :=
  {{f x | x ∈ AbsSolid P} | f ∈ motions}

def AbsIsRealTiling (T : Set (Set AbsRealPoint)) : Prop :=
  ∀ᵐ x ∂MeasureTheory.volume, ∃! A ∈ T, x ∈ A

def AbsRealTiles (P : AbsPrototile) (motions : Set AbsMotion) : Prop :=
  ∃ T ⊆ AbsRealPlacements P motions, AbsIsRealTiling T

def AbsIsRealPeriod (T : Set (Set AbsRealPoint)) (u : AbsRealPoint) : Prop :=
  ∀ A, A ∈ T ↔ {x + u | x ∈ A} ∈ T

def AbsRealFullyPeriodic (T : Set (Set AbsRealPoint)) : Prop :=
  ∃ u v, LinearIndependent ℝ ![u, v] ∧ AbsIsRealPeriod T u ∧ AbsIsRealPeriod T v

def AbsTranslationInvariant (motions : Set AbsMotion) : Prop :=
  ∀ f ∈ motions, ∀ v : AbsRealPoint, ∃ g ∈ motions, ∀ p, g p = f p + v

def AbsCentrallySymmetric (P : AbsPrototile) : Prop :=
  ∃ c : AbsPoint, ∀ p : AbsPoint, c - p ∈ P ↔ p ∈ P

def AbsQuarterTurn : AbsPoint → AbsPoint := fun (x, y) => (-y, x)

def AbsLatticeRigidMotions : Set (AbsPoint → AbsPoint) :=
  {(t + ·) ∘ AbsQuarterTurn^[k] | (t : AbsPoint) (k : ℕ)}

def AbsRealLatticeRigidMotions : Set AbsMotion :=
  {f | ∃ g ∈ AbsLatticeRigidMotions, ∀ p, f (AbsToReal p) = AbsToReal (g p)}

noncomputable section

def half : AbsRealPoint := WithLp.toLp 2 ![((1 : ℝ) / 2), (1 / 2)]

def toPlane (x : AbsRealPoint) : FourKey.Plane := (x 0, x 1)
def ofPlane (z : FourKey.Plane) : AbsRealPoint := WithLp.toLp 2 ![z.1, z.2]

theorem toPlane_ofPlane (z : FourKey.Plane) : toPlane (ofPlane z) = z := by
  rcases z with ⟨a, b⟩
  rfl

theorem ofPlane_toPlane (x : AbsRealPoint) : ofPlane (toPlane x) = x := by
  ext i
  fin_cases i <;> rfl

theorem toPlane_add (x y : AbsRealPoint) : toPlane (x + y) = toPlane x + toPlane y := by
  rfl

theorem toPlane_sub (x y : AbsRealPoint) : toPlane (x - y) = toPlane x - toPlane y := by
  rfl

def conjFrame (f : AbsMotion) : FourKey.Frame where
  toFun z := toPlane (f (ofPlane z + half) - half)
  invFun z := toPlane (f.symm (ofPlane z + half) - half)
  left_inv z := by simp [ofPlane_toPlane, toPlane_ofPlane]
  right_inv z := by simp [ofPlane_toPlane, toPlane_ofPlane]
  continuous_toFun := by
    have hcont : Continuous (fun z : FourKey.Plane => f (ofPlane z + half) - half) := by
      have hof : Continuous ofPlane := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
        refine continuous_pi fun i => ?_
        fin_cases i
        · simpa using continuous_fst
        · simpa using continuous_snd
      exact (f.continuous.comp (hof.add continuous_const)).sub continuous_const
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hcont).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp hcont)
  continuous_invFun := by
    have hcont : Continuous (fun z : FourKey.Plane => f.symm (ofPlane z + half) - half) := by
      have hof : Continuous ofPlane := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
        refine continuous_pi fun i => ?_
        fin_cases i
        · simpa using continuous_fst
        · simpa using continuous_snd
      exact (f.symm.continuous.comp (hof.add continuous_const)).sub continuous_const
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hcont).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp hcont)

theorem conjFrame_apply (f : AbsMotion) (z : FourKey.Plane) :
    conjFrame f z = toPlane (f (ofPlane z + half) - half) := rfl

theorem conjFrame_inj : Function.Injective conjFrame := by
  intro f g h
  apply AffineIsometryEquiv.ext
  intro x
  have h1 := congrArg (fun k : FourKey.Frame => k (toPlane (x - half))) h
  rw [conjFrame_apply, conjFrame_apply, ofPlane_toPlane, sub_add_cancel] at h1
  have h2 := congrArg ofPlane h1
  rw [ofPlane_toPlane, ofPlane_toPlane] at h2
  exact sub_left_inj.mp h2

theorem conjFrame_rigid (f : AbsMotion) : FourKey.Rigid (conjFrame f) := by
  let e₀ : AbsRealPoint := ofPlane (1, 0)
  let e₁ : AbsRealPoint := ofPlane (0, 1)
  let L := f.linearIsometryEquiv
  let v₀ := L e₀
  let v₁ := L e₁
  have inner_eq (x y : AbsRealPoint) :
      inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have h00 : (v₀ 0)^2 + (v₀ 1)^2 = 1 := by
    have h := L.inner_map_map e₀ e₀
    rw [inner_eq, inner_eq] at h
    have : e₀ 0 = 1 ∧ e₀ 1 = 0 := ⟨rfl, rfl⟩
    nlinarith [h, this.1, this.2]
  have h11 : (v₁ 0)^2 + (v₁ 1)^2 = 1 := by
    have h := L.inner_map_map e₁ e₁
    rw [inner_eq, inner_eq] at h
    have : e₁ 0 = 0 ∧ e₁ 1 = 1 := ⟨rfl, rfl⟩
    nlinarith [h, this.1, this.2]
  have h01 : v₀ 0 * v₁ 0 + v₀ 1 * v₁ 1 = 0 := by
    have h := L.inner_map_map e₀ e₁
    rw [inner_eq, inner_eq] at h
    have h0 : e₀ 0 = 1 ∧ e₀ 1 = 0 := ⟨rfl, rfl⟩
    have h1 : e₁ 0 = 0 ∧ e₁ 1 = 1 := ⟨rfl, rfl⟩
    nlinarith [h, h0.1, h0.2, h1.1, h1.2]
  obtain ⟨M, _, hM⟩ := FourKey.orthogonal (a := (f half - half) 0) (b := (f half - half) 1)
    h00 h11 h01
  refine ⟨M, Homeomorph.ext fun z => ?_⟩
  rw [hM z, conjFrame_apply]
  have hdecomp : ofPlane z = z.1 • e₀ + z.2 • e₁ := by
    ext i
    fin_cases i <;> simp [ofPlane, e₀, e₁]
  have hf : f (ofPlane z + half) - half = (f half - half) + (z.1 • v₀ + z.2 • v₁) := by
    have hv := f.map_vadd half (ofPlane z)
    simp only [vadd_eq_add] at hv
    rw [hv]
    change (L (ofPlane z) + f half) - half = _
    rw [hdecomp, map_add, map_smul, map_smul]
    abel
  rw [hf]
  simp only [toPlane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ext <;> dsimp <;> ring

theorem solid_iff (P : Shape) (x : AbsRealPoint) :
    x ∈ AbsSolid P ↔ toPlane (x - half) ∈ FourKey.solid P := by
  constructor
  · rintro ⟨⟨a, b⟩, hp, h⟩
    have h0 : (a : ℝ) ≤ x 0 ∧ x 0 ≤ a + 1 := h 0
    have h1 : (b : ℝ) ≤ x 1 ∧ x 1 ≤ b + 1 := h 1
    refine ⟨(a, b), hp, ?_, ?_⟩
    · change |(x 0 - (1 : ℝ) / 2) - (a : ℝ)| ≤ 1 / 2
      rw [abs_le]; constructor <;> linarith
    · change |(x 1 - (1 : ℝ) / 2) - (b : ℝ)| ≤ 1 / 2
      rw [abs_le]; constructor <;> linarith
  · rintro ⟨⟨a, b⟩, hp, h0, h1⟩
    change |(x 0 - (1 : ℝ) / 2) - (a : ℝ)| ≤ 1 / 2 at h0
    change |(x 1 - (1 : ℝ) / 2) - (b : ℝ)| ≤ 1 / 2 at h1
    rw [abs_le] at h0 h1
    refine ⟨(a, b), hp, fun i => ?_⟩
    fin_cases i
    · change (a : ℝ) ≤ x 0 ∧ x 0 ≤ a + 1; constructor <;> linarith
    · change (b : ℝ) ≤ x 1 ∧ x 1 ≤ b + 1; constructor <;> linarith

theorem conjFrame_image (f : AbsMotion) (P : Shape) (x : AbsRealPoint) :
    x ∈ f '' AbsSolid P ↔ toPlane (x - half) ∈ conjFrame f '' FourKey.solid P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨toPlane (y - half), (solid_iff P y).mp hy, ?_⟩
    rw [conjFrame_apply, ofPlane_toPlane, sub_add_cancel]
  · rintro ⟨z, hz, hzx⟩
    refine ⟨ofPlane z + half, (solid_iff P _).mpr (by simpa [toPlane_ofPlane] using hz), ?_⟩
    rw [conjFrame_apply] at hzx
    have h1 := congrArg ofPlane hzx
    rw [ofPlane_toPlane, ofPlane_toPlane] at h1
    exact sub_left_inj.mp h1

private def phi : AbsRealPoint → FourKey.Plane := fun x => toPlane (x - half)
private def psi : FourKey.Plane → AbsRealPoint := fun z => ofPlane z + half

private theorem phi_psi (z : FourKey.Plane) : phi (psi z) = z := by
  simp [phi, psi, toPlane_ofPlane]

private theorem psi_phi (x : AbsRealPoint) : psi (phi x) = x := by
  simp [phi, psi, ofPlane_toPlane]

private theorem phi_mp : MeasureTheory.MeasurePreserving phi MeasureTheory.volume MeasureTheory.volume := by
  have h1 := MeasureTheory.measurePreserving_sub_right
    (MeasureTheory.volume : MeasureTheory.Measure AbsRealPoint) half
  have h2 := PiLp.volume_preserving_ofLp (Fin 2)
  have h3 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h3.comp (h2.comp h1)

private theorem psi_mp : MeasureTheory.MeasurePreserving psi MeasureTheory.volume MeasureTheory.volume := by
  have h1 := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h2 := PiLp.volume_preserving_toLp (Fin 2)
  have h3 := MeasureTheory.measurePreserving_add_right
    (MeasureTheory.volume : MeasureTheory.Measure AbsRealPoint) half
  have he : psi = (fun x : AbsRealPoint => x + half) ∘
      (WithLp.toLp 2) ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
    funext z; rcases z with ⟨a, b⟩; ext i; fin_cases i <;> rfl
  rw [he]
  exact h3.comp (h2.comp h1)

private theorem realTiles_iff_motionRealTiles (P : AbsPrototile) (motions : Set AbsMotion) :
    AbsRealTiles P motions ↔
      ∃ T ⊆ motions, ∀ᵐ x ∂MeasureTheory.volume, ∃! f ∈ T, x ∈ f '' AbsSolid P := by
  constructor
  · rintro ⟨T, hTsub, hT⟩
    let pick : T → AbsMotion := fun A => Classical.choose (hTsub A.2)
    have hpick_mem (A : T) : pick A ∈ motions := (Classical.choose_spec (hTsub A.2)).1
    have hpick_img (A : T) : pick A '' AbsSolid P = A.1 := (Classical.choose_spec (hTsub A.2)).2
    refine ⟨Set.range pick, ?_, ?_⟩
    · rintro _ ⟨A, rfl⟩
      exact hpick_mem A
    · filter_upwards [hT] with x hx
      obtain ⟨A, ⟨hA, hxA⟩, huniq⟩ := hx
      refine ⟨pick ⟨A, hA⟩, ⟨⟨⟨A, hA⟩, rfl⟩, ?_⟩, ?_⟩
      · rw [hpick_img]; exact hxA
      · rintro _ ⟨⟨B, rfl⟩, hxB⟩
        rw [hpick_img] at hxB
        exact congrArg pick (Subtype.ext (huniq B.1 ⟨B.2, hxB⟩))
  · rintro ⟨T, hTsub, hT⟩
    refine ⟨(fun f : AbsMotion => f '' AbsSolid P) '' T, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hTsub hf, rfl⟩
    · filter_upwards [hT] with x hx
      obtain ⟨f, ⟨hf, hfx⟩, huniq⟩ := hx
      refine ⟨f '' AbsSolid P, ⟨⟨f, hf, rfl⟩, hfx⟩, ?_⟩
      rintro _ ⟨⟨g, hg, rfl⟩, hgx⟩
      exact congrArg (fun h : AbsMotion => h '' AbsSolid P) (huniq g ⟨hg, hgx⟩)

theorem realTiles_iff_planeTiles (P : Shape) (motions : Set AbsMotion) :
    AbsRealTiles P motions ↔ FourKey.PlaneTiles (conjFrame '' motions) P := by
  rw [realTiles_iff_motionRealTiles]
  constructor
  · rintro ⟨T, hT, hae⟩
    refine ⟨conjFrame '' T, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨conjFrame_rigid f, ⟨f, hT hf, rfl⟩⟩
    · filter_upwards [psi_mp.quasiMeasurePreserving.ae hae] with z hz
      obtain ⟨f, ⟨hf, hfx⟩, hu⟩ := hz
      refine ⟨conjFrame f, ⟨⟨f, hf, rfl⟩, ?_⟩, ?_⟩
      · rw [← phi_psi z]; exact (conjFrame_image f P (psi z)).mp hfx
      · rintro _ ⟨⟨g, hg, rfl⟩, hgx⟩
        rw [← phi_psi z] at hgx
        exact congrArg conjFrame (hu g ⟨hg, (conjFrame_image g P (psi z)).mpr hgx⟩)
  · rintro ⟨F, hF, hae⟩
    let T : Set AbsMotion := conjFrame ⁻¹' F ∩ motions
    refine ⟨T, Set.inter_subset_right, ?_⟩
    filter_upwards [phi_mp.quasiMeasurePreserving.ae hae] with x hx
    obtain ⟨g, ⟨hg, hgx⟩, hu⟩ := hx
    obtain ⟨_, f, hfm, rfl⟩ := hF g hg
    refine ⟨f, ⟨⟨hg, hfm⟩, (conjFrame_image f P x).mpr hgx⟩, ?_⟩
    rintro f' ⟨⟨hf'F, _⟩, hfx'⟩
    exact conjFrame_inj (hu (conjFrame f') ⟨hf'F, (conjFrame_image f' P x).mp hfx'⟩)

/-! ### Co-RE membership for translation-invariant Euclidean motion families -/

private theorem motion_home_inj : Function.Injective FourKey.Motion.home := by
  intro M₁ M₂ h
  have hact (z : FourKey.Plane) : M₁.act z = M₂.act z := congrArg (fun f : FourKey.Frame => f z) h
  have h0 := hact (0, 0)
  have h10 := hact (1, 0)
  have h01 := hact (0, 1)
  simp only [FourKey.Motion.act, Prod.mk.injEq, mul_zero, sub_zero, add_zero, mul_one,
    zero_sub] at h0 h10 h01
  have ha : M₁.a = M₂.a := h0.1
  have hb : M₁.b = M₂.b := h0.2
  have hs : M₁.s = M₂.s := by linarith [h10.2, hb]
  have hc : M₁.c = M₂.c := by linarith [h01.2, hb]
  have hd : M₁.d = M₂.d := by
    have hdc : (M₁.d : ℝ) * M₁.c = (M₂.d : ℝ) * M₁.c := by
      have h1 := h10.1; rw [ha, ← hc] at h1; linarith
    have hds : (M₁.d : ℝ) * M₁.s = (M₂.d : ℝ) * M₁.s := by
      have h1 := h01.1; rw [ha, ← hs] at h1; linarith
    rcases M₁.sign with h1 | h1 <;> rcases M₂.sign with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2] at hdc hds; norm_num at hdc hds; nlinarith [M₁.norm]
    · rw [h1, h2] at hdc hds; norm_num at hdc hds; nlinarith [M₁.norm]
    · rw [h1, h2]
  cases M₁; cases M₂
  simp only [FourKey.Motion.mk.injEq]
  exact ⟨ha, hb, hc, hs, hd⟩

theorem realTiles_coRE {motions : Set AbsMotion} (ht : AbsTranslationInvariant motions) :
    LeanWang.CoREPred fun P : AbsPrototile => AbsRealTiles P motions := by
  let allowed : Set FourKey.Motion := {M | M.home ∈ conjFrame '' motions}
  have hTI : FourKey.TranslationInvariantM allowed := by
    intro M hM x y
    rcases hM with ⟨f, hf, hfeq⟩
    let v : AbsRealPoint := ofPlane (x, y)
    obtain ⟨g, hg, hgp⟩ := ht f hf v
    refine ⟨g, hg, Homeomorph.ext fun z => ?_⟩
    rw [conjFrame_apply, hgp]
    change toPlane ((f (ofPlane z + half) + v) - half) =
      ((FourKey.shiftMotion x y).comp M).act z
    have hv : (f (ofPlane z + half) + v) - half = (f (ofPlane z + half) - half) + v := by abel
    rw [hv, toPlane_add, toPlane_ofPlane]
    have hfz : toPlane (f (ofPlane z + half) - half) = M.act z := by
      have := congrArg (fun k : FourKey.Frame => k z) hfeq
      exact this
    rw [hfz, FourKey.Motion.comp_act]
    simp [FourKey.shiftMotion, FourKey.Motion.act, add_comm]
  have heq (P : AbsPrototile) :
      AbsRealTiles P motions ↔
        ∃ Q ⊆ allowed, ∀ᵐ z : FourKey.Plane, ∃! M ∈ Q, z ∈ M.home '' FourKey.solid P := by
    rw [realTiles_iff_planeTiles]
    constructor
    · rintro ⟨F, hF, hae⟩
      let Q : Set FourKey.Motion := FourKey.Motion.home ⁻¹' F
      refine ⟨Q, ?_, ?_⟩
      · intro M hM
        exact (hF M.home hM).2
      · filter_upwards [hae] with z hz
        obtain ⟨g, ⟨hgF, hgz⟩, hu⟩ := hz
        obtain ⟨M, rfl⟩ := (hF g hgF).1
        refine ⟨M, ⟨hgF, hgz⟩, ?_⟩
        rintro M' ⟨hM'F, hM'z⟩
        exact motion_home_inj (hu M'.home ⟨hM'F, hM'z⟩)
    · rintro ⟨Q, hQ, hae⟩
      refine ⟨FourKey.Motion.home '' Q, ?_, ?_⟩
      · rintro _ ⟨M, hMQ, rfl⟩
        exact ⟨⟨M, rfl⟩, hQ hMQ⟩
      · filter_upwards [hae] with z hz
        obtain ⟨M, ⟨hMQ, hMz⟩, hu⟩ := hz
        refine ⟨M.home, ⟨⟨M, hMQ, rfl⟩, hMz⟩, ?_⟩
        rintro _ ⟨⟨M', hM'Q, rfl⟩, hM'z⟩
        exact congrArg FourKey.Motion.home (hu M' ⟨hM'Q, hM'z⟩)
  exact (FourKey.planeTiles_coRE_of_translationInvariant hTI).of_eq fun P =>
    not_congr (heq P).symm

/-! ### Real aperiodicity from lattice non-double-periodicity -/

private def shiftCellSet (w : Cell) (A : Set Cell) : Set Cell :=
  {p + w | p ∈ A}

private theorem shiftCellSet_zero (A : Set Cell) : shiftCellSet 0 A = A := by
  ext x; simp [shiftCellSet]

private theorem shiftCellSet_add (w₁ w₂ : Cell) (A : Set Cell) :
    shiftCellSet w₂ (shiftCellSet w₁ A) = shiftCellSet (w₁ + w₂) A := by
  ext x
  constructor
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, (add_assoc p w₁ w₂).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p + w₁, ⟨p, hp, rfl⟩, add_assoc p w₁ w₂⟩

private theorem shiftCellSet_eq_self_imp_zero {A : Set Cell} (hfin : A.Finite)
    (hne : A.Nonempty) {w : Cell} (hw : shiftCellSet w A = A) : w = 0 := by
  by_contra hne0
  obtain ⟨x, hx⟩ := hne
  have hmem : ∀ n : ℕ, x + (n : ℤ) • w ∈ A := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have : (x + (n : ℤ) • w) + w ∈ shiftCellSet w A := ⟨x + (n : ℤ) • w, ih, rfl⟩
      rw [hw] at this
      have heq : x + ((n + 1 : ℕ) : ℤ) • w = (x + (n : ℤ) • w) + w := by
        ext <;> simp [zsmul_eq_mul] <;> ring
      rwa [heq]
  have hinj : Function.Injective (fun n : ℕ => x + (n : ℤ) • w) := by
    intro m n hmn
    have hsub : ((m : ℤ) - (n : ℤ)) • w = 0 := by
      have h1 : (m : ℤ) • w = (n : ℤ) • w := add_left_cancel hmn
      rw [sub_smul, h1, sub_self]
    have hcoeff : (m : ℤ) - (n : ℤ) = 0 := by
      have hw12 : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne0 (Prod.ext hall.1 hall.2)
      rcases hw12 with h1 | h2
      · have := congrArg Prod.fst hsub
        simp [zsmul_eq_mul] at this
        exact this.resolve_right h1
      · have := congrArg Prod.snd hsub
        simp [zsmul_eq_mul] at this
        exact this.resolve_right h2
    omega
  exact (Set.infinite_range_of_injective hinj) (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hmem n))

private theorem cellPeriod_zsmul {T : Set (Set Cell)} {u : Cell}
    (hu : ∀ A, A ∈ T ↔ {p + u | p ∈ A} ∈ T) (n : ℤ) (A : Set Cell) :
    shiftCellSet (n • u) A ∈ T ↔ A ∈ T := by
  induction n using Int.induction_on generalizing A with
  | zero => simp [shiftCellSet_zero]
  | succ m ih =>
    have hstep : shiftCellSet (((m : ℤ) + 1) • u) A = shiftCellSet u (shiftCellSet ((m : ℤ) • u) A) := by
      rw [shiftCellSet_add, add_smul, one_smul]
    rw [hstep]
    exact (hu (shiftCellSet ((m : ℤ) • u) A)).symm.trans (ih A)
  | pred m ih =>
    have hstep : shiftCellSet u (shiftCellSet ((-(m : ℤ) - 1) • u) A) =
        shiftCellSet (-(m : ℤ) • u) A := by
      rw [shiftCellSet_add]
      congr 1
      ext <;> simp [zsmul_eq_mul] <;> ring
    have h1 := (hu (shiftCellSet ((-(m : ℤ) - 1) • u) A)).symm
    change shiftCellSet u (shiftCellSet ((-(m : ℤ) - 1) • u) A) ∈ T ↔ _ at h1
    rw [← h1, hstep]
    exact ih A

private theorem periodic_independent_of_set_tiling {s : Shape} {T : Set (Set Cell)}
    (hTsub : ∀ A ∈ T, ∃ (k : ℕ) (t : Cell), k < 4 ∧ A = {t + turns k x | x ∈ s})
    (hT : ∀ z : Cell, ∃! A ∈ T, z ∈ A)
    {wu wv : Cell} (hdet : wu.1 * wv.2 - wu.2 * wv.1 ≠ 0)
    (hwu : ∀ A, A ∈ T ↔ {p + wu | p ∈ A} ∈ T)
    (hwv : ∀ A, A ∈ T ↔ {p + wv | p ∈ A} ∈ T) :
    Periodic.Independent s := by
  classical
  have hsne : s ≠ [] := by
    intro hnil
    obtain ⟨A, ⟨hA, h0A⟩, _⟩ := hT (0, 0)
    obtain ⟨k, t, _, rfl⟩ := hTsub A hA
    obtain ⟨x, hx, _⟩ := h0A
    simp [hnil] at hx
  have hAfin (A : T) : A.1.Finite := by
    obtain ⟨k, t, _, hA⟩ := hTsub A.1 A.2
    rw [hA]
    exact (List.finite_toSet s).image (fun x => t + turns k x)
  have hAne (A : T) : A.1.Nonempty := by
    obtain ⟨k, t, _, hA⟩ := hTsub A.1 A.2
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s hsne
    rw [hA]
    exact ⟨t + turns k x, x, hx, rfl⟩
  have hlin_zero {a b : ℤ} (hab : a • wu + b • wv = 0) : a = 0 ∧ b = 0 := by
    have h1 : a * wu.1 + b * wv.1 = 0 := by simpa [zsmul_eq_mul] using congrArg Prod.fst hab
    have h2 : a * wu.2 + b * wv.2 = 0 := by simpa [zsmul_eq_mul] using congrArg Prod.snd hab
    have ha : a * (wu.1 * wv.2 - wu.2 * wv.1) = 0 := by linear_combination wv.2 * h1 - wv.1 * h2
    have hb : b * (wu.1 * wv.2 - wu.2 * wv.1) = 0 := by linear_combination -wu.2 * h1 + wu.1 * h2
    exact ⟨(mul_eq_zero.mp ha).resolve_right hdet, (mul_eq_zero.mp hb).resolve_right hdet⟩
  have huniq_ab {A : T} {a₁ b₁ a₂ b₂ : ℤ}
      (heq : shiftCellSet (a₁ • wu + b₁ • wv) A.1 = shiftCellSet (a₂ • wu + b₂ • wv) A.1) :
      a₁ = a₂ ∧ b₁ = b₂ := by
    have h1 := congrArg (shiftCellSet (-(a₂ • wu + b₂ • wv))) heq
    rw [shiftCellSet_add, shiftCellSet_add, add_neg_cancel, shiftCellSet_zero] at h1
    have hdiff : (a₁ • wu + b₁ • wv) + -(a₂ • wu + b₂ • wv) = (a₁ - a₂) • wu + (b₁ - b₂) • wv := by
      ext <;> simp [zsmul_eq_mul] <;> ring
    rw [hdiff] at h1
    have ⟨ha, hb⟩ := hlin_zero (shiftCellSet_eq_self_imp_zero (hAfin A) (hAne A) h1)
    omega
  let rel : T → T → Prop := fun A B => ∃ a b : ℤ, B.1 = shiftCellSet (a • wu + b • wv) A.1
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun A => ⟨0, 0, by simp [shiftCellSet_zero]⟩, ?_, ?_⟩
    · rintro A B ⟨a, b, hAB⟩
      refine ⟨-a, -b, ?_⟩
      rw [hAB, shiftCellSet_add]
      have h0 : (a • wu + b • wv) + ((-a) • wu + (-b) • wv) = 0 := by
        ext <;> simp [zsmul_eq_mul] <;> ring
      rw [h0, shiftCellSet_zero]
    · rintro A B C ⟨a₁, b₁, hAB⟩ ⟨a₂, b₂, hBC⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [hBC, hAB, shiftCellSet_add]
      congr 1
      ext <;> simp [zsmul_eq_mul] <;> ring
  let orbSetoid : Setoid T := ⟨rel, hrel_equiv⟩
  let rep : T → T := fun A => Quotient.out (Quotient.mk orbSetoid A)
  have hrep_rel (A : T) : rel (rep A) A := Quotient.exact (Quotient.out_eq (Quotient.mk orbSetoid A))
  have hrep_eq {A B : T} (hAB : rel A B) : rep A = rep B :=
    congrArg Quotient.out (Quotient.sound hAB)
  let kRep : T → ℕ := fun B => Classical.choose (hTsub B.1 B.2)
  let tRep : T → Cell := fun B => Classical.choose (Classical.choose_spec (hTsub B.1 B.2))
  have hRep_spec (B : T) : kRep B < 4 ∧ B.1 = {tRep B + turns (kRep B) x | x ∈ s} :=
    Classical.choose_spec (Classical.choose_spec (hTsub B.1 B.2))
  let aOf : T → ℤ := fun A => Classical.choose (hrep_rel A)
  let bOf : T → ℤ := fun A => Classical.choose (Classical.choose_spec (hrep_rel A))
  have hab_spec (A : T) : A.1 = shiftCellSet (aOf A • wu + bOf A • wv) (rep A).1 :=
    Classical.choose_spec (Classical.choose_spec (hrep_rel A))
  let chosen : T → Periodic.Placement :=
    fun A => (kRep (rep A), tRep (rep A) + (aOf A • wu + bOf A • wv))
  have hchosen_lt (A : T) : (chosen A).1 < 4 := (hRep_spec (rep A)).1
  have hchosen_img (A : T) : {(chosen A).2 + turns (chosen A).1 x | x ∈ s} = A.1 := by
    rw [hab_spec A, (hRep_spec (rep A)).2]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨tRep (rep A) + turns (kRep (rep A)) x, ⟨x, hx, rfl⟩, ?_⟩
      change tRep (rep A) + turns (kRep (rep A)) x + (aOf A • wu + bOf A • wv) =
        tRep (rep A) + (aOf A • wu + bOf A • wv) + turns (kRep (rep A)) x
      abel
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change tRep (rep A) + (aOf A • wu + bOf A • wv) + turns (kRep (rep A)) x =
        tRep (rep A) + turns (kRep (rep A)) x + (aOf A • wu + bOf A • wv)
      abel
  have hchosen_shift_u (A : T) (m : ℤ) :
      chosen ⟨shiftCellSet (m • wu) A.1, (cellPeriod_zsmul hwu m A.1).mpr A.2⟩ =
        ((chosen A).1, (chosen A).2 + m • wu) := by
    let B : T := ⟨shiftCellSet (m • wu) A.1, (cellPeriod_zsmul hwu m A.1).mpr A.2⟩
    have hrelAB : rel A B := ⟨m, 0, by simp [B]⟩
    have hrepB : rep B = rep A := (hrep_eq hrelAB).symm
    have hB1 : shiftCellSet (aOf B • wu + bOf B • wv) (rep A).1 =
        shiftCellSet ((aOf A + m) • wu + bOf A • wv) (rep A).1 := by
      have h1 := hab_spec B
      rw [hrepB] at h1
      rw [← h1]
      change shiftCellSet (m • wu) A.1 = _
      rw [hab_spec A, shiftCellSet_add]
      congr 1
      ext <;> simp [zsmul_eq_mul] <;> ring
    obtain ⟨ha, hb⟩ := huniq_ab hB1
    change chosen B = ((chosen A).1, (chosen A).2 + m • wu)
    refine Prod.ext (by simp [chosen, hrepB]) ?_
    simp only [chosen, hrepB, ha, hb]
    ext <;> simp [zsmul_eq_mul] <;> ring
  have hchosen_shift_v (A : T) (m : ℤ) :
      chosen ⟨shiftCellSet (m • wv) A.1, (cellPeriod_zsmul hwv m A.1).mpr A.2⟩ =
        ((chosen A).1, (chosen A).2 + m • wv) := by
    let B : T := ⟨shiftCellSet (m • wv) A.1, (cellPeriod_zsmul hwv m A.1).mpr A.2⟩
    have hrelAB : rel A B := ⟨0, m, by simp [B]⟩
    have hrepB : rep B = rep A := (hrep_eq hrelAB).symm
    have hB1 : shiftCellSet (aOf B • wu + bOf B • wv) (rep A).1 =
        shiftCellSet (aOf A • wu + (bOf A + m) • wv) (rep A).1 := by
      have h1 := hab_spec B
      rw [hrepB] at h1
      rw [← h1]
      change shiftCellSet (m • wv) A.1 = _
      rw [hab_spec A, shiftCellSet_add]
      congr 1
      ext <;> simp [zsmul_eq_mul] <;> ring
    obtain ⟨ha, hb⟩ := huniq_ab hB1
    change chosen B = ((chosen A).1, (chosen A).2 + m • wv)
    refine Prod.ext (by simp [chosen, hrepB]) ?_
    simp only [chosen, hrepB, ha, hb]
    ext <;> simp [zsmul_eq_mul] <;> ring
  refine ⟨Set.range chosen, wu, wv, ?_, ?_, ?_, hdet⟩
  · intro z
    obtain ⟨A, ⟨hA, hzA⟩, huniq⟩ := hT z
    have hcov : Covers s (chosen ⟨A, hA⟩) z := by
      have hz' : z ∈ {(chosen ⟨A, hA⟩).2 + turns (chosen ⟨A, hA⟩).1 x | x ∈ s} := by
        rw [hchosen_img]; exact hzA
      obtain ⟨x, hx, hxe⟩ := hz'
      exact ⟨hchosen_lt ⟨A, hA⟩, x, hx, hxe⟩
    refine ⟨chosen ⟨A, hA⟩, ⟨⟨⟨A, hA⟩, rfl⟩, hcov⟩, ?_⟩
    rintro _ ⟨⟨B, rfl⟩, _, x, hx, hxe⟩
    have hzB : z ∈ B.1 := by rw [← hchosen_img B]; exact ⟨x, hx, hxe⟩
    exact congrArg chosen (Subtype.ext (huniq B.1 ⟨B.2, hzB⟩))
  · intro k x
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨⟨shiftCellSet ((-1 : ℤ) • wu) B.1, (cellPeriod_zsmul hwu (-1) B.1).mpr B.2⟩, ?_⟩
      rw [hchosen_shift_u B (-1), hB]
      refine Prod.ext rfl ?_
      ext <;> simp
    · rintro ⟨A, hA⟩
      refine ⟨⟨shiftCellSet ((1 : ℤ) • wu) A.1, (cellPeriod_zsmul hwu 1 A.1).mpr A.2⟩, ?_⟩
      rw [hchosen_shift_u A 1, hA]
      simp
  · intro k x
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨⟨shiftCellSet ((-1 : ℤ) • wv) B.1, (cellPeriod_zsmul hwv (-1) B.1).mpr B.2⟩, ?_⟩
      rw [hchosen_shift_v B (-1), hB]
      refine Prod.ext rfl ?_
      ext <;> simp
    · rintro ⟨A, hA⟩
      refine ⟨⟨shiftCellSet ((1 : ℤ) • wv) A.1, (cellPeriod_zsmul hwv 1 A.1).mpr A.2⟩, ?_⟩
      rw [hchosen_shift_v A 1, hA]
      simp

theorem real_no_period {s : Shape} (hno : ¬ Periodic.Independent s)
    {T : Set (Set AbsRealPoint)}
    (hTsub : T ⊆ AbsRealPlacements (FourKey.replace s) Set.univ)
    (hT : AbsIsRealTiling T) :
    ∀ v ≠ 0, ¬ AbsIsRealPeriod T v := by
  intro u hu_ne hu
  let pick : T → AbsMotion := fun A => Classical.choose (hTsub A.2)
  have hpick_img (A : T) : pick A '' AbsSolid (FourKey.replace s) = A.1 :=
    (Classical.choose_spec (hTsub A.2)).2
  let P : Set FourKey.Frame := conjFrame '' Set.range pick
  have hrig : ∀ f ∈ P, FourKey.Rigid f := by
    rintro _ ⟨f, _, rfl⟩
    exact conjFrame_rigid f
  have hgood_ae : ∀ᵐ z : FourKey.Plane, z ∈ FourKey.good (FourKey.replace s) P := by
    filter_upwards [psi_mp.quasiMeasurePreserving.ae hT] with z hz
    obtain ⟨A, ⟨hA, hzA⟩, huniq⟩ := hz
    refine ⟨conjFrame (pick ⟨A, hA⟩), ⟨⟨pick ⟨A, hA⟩, ⟨⟨A, hA⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · rw [← phi_psi z]
      exact (conjFrame_image (pick ⟨A, hA⟩) (FourKey.replace s) (psi z)).mp
        (by rwa [hpick_img ⟨A, hA⟩])
    · rintro _ ⟨⟨_, ⟨B, rfl⟩, rfl⟩, hBz⟩
      rw [← phi_psi z] at hBz
      have hBpsi : psi z ∈ B.1 := by
        rw [← hpick_img B]
        exact (conjFrame_image (pick B) (FourKey.replace s) (psi z)).mpr hBz
      exact congrArg (fun C : T => conjFrame (pick C)) (Subtype.ext (huniq B.1 ⟨B.2, hBpsi⟩))
  have hdense : Dense (FourKey.good (FourKey.replace s) P) := MeasureTheory.Measure.dense_of_ae hgood_ae
  have hu_plane : toPlane u ≠ 0 := by
    intro h0
    apply hu_ne
    ext i
    fin_cases i
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
  have hframe_phi (A : T) :
      conjFrame (pick A) '' FourKey.solid (FourKey.replace s) = phi '' A.1 := by
    ext z
    have hL : z ∈ conjFrame (pick A) '' FourKey.solid (FourKey.replace s) ↔ psi z ∈ A.1 := by
      have := (conjFrame_image (pick A) (FourKey.replace s) (psi z)).symm
      rw [hpick_img A] at this
      change phi (psi z) ∈ _ ↔ _ at this
      rwa [phi_psi z] at this
    rw [hL]
    constructor
    · intro hmem; exact ⟨psi z, hmem, phi_psi z⟩
    · rintro ⟨x, hx, hxe⟩
      have : x = psi z := by rw [← psi_phi x, hxe]
      rwa [← this]
  have himg_eq :
      (fun g : FourKey.Frame => g '' FourKey.solid (FourKey.replace s)) '' P =
        (fun A : Set AbsRealPoint => phi '' A) '' T := by
    ext B
    constructor
    · rintro ⟨_, ⟨_, ⟨A, rfl⟩, rfl⟩, rfl⟩
      exact ⟨A.1, A.2, (hframe_phi A).symm⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨conjFrame (pick ⟨A, hA⟩), ⟨pick ⟨A, hA⟩, ⟨⟨A, hA⟩, rfl⟩, rfl⟩, hframe_phi ⟨A, hA⟩⟩
  have hphi_inj : Function.Injective phi := Function.LeftInverse.injective psi_phi
  have hshift_comm (w : AbsRealPoint) (A : Set AbsRealPoint) :
      (fun z : FourKey.Plane => z + toPlane w) '' (phi '' A) = phi '' {x + w | x ∈ A} := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x + w, ⟨x, hx, rfl⟩, ?_⟩
      change toPlane ((x + w) - half) = toPlane (x - half) + toPlane w
      have : (x + w) - half = (x - half) + w := by abel
      rw [this, toPlane_add]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨phi x, ⟨x, hx, rfl⟩, ?_⟩
      change toPlane (x - half) + toPlane w = toPlane ((x + w) - half)
      have : (x + w) - half = (x - half) + w := by abel
      rw [this, toPlane_add]
  have hper_transfer (w : AbsRealPoint) (hw : AbsIsRealPeriod T w) :
      ∀ B, B ∈ (fun g : FourKey.Frame => g '' FourKey.solid (FourKey.replace s)) '' P ↔
        (fun z : FourKey.Plane => z + toPlane w) '' B ∈
          (fun g : FourKey.Frame => g '' FourKey.solid (FourKey.replace s)) '' P := by
    intro B
    rw [himg_eq]
    have hB : B = phi '' (psi '' B) := by
      ext z
      constructor
      · intro hz; exact ⟨psi z, ⟨z, hz, rfl⟩, phi_psi z⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [phi_psi]
    conv_lhs => rw [hB]
    conv_rhs => rw [hB, hshift_comm]
    have hmem_phi (C : Set AbsRealPoint) :
        phi '' C ∈ (fun A : Set AbsRealPoint => phi '' A) '' T ↔ C ∈ T := by
      constructor
      · rintro ⟨A, hA, hAC⟩
        rwa [← Set.image_injective.mpr hphi_inj hAC]
      · intro hC; exact ⟨C, hC, rfl⟩
    rw [hmem_phi, hmem_phi]
    exact hw (psi '' B)
  obtain ⟨T_L, hTL_sub, hTL_tile, wu, hwu_ne, hwu⟩ :=
    FourKey.recover_single_period_dense hrig hdense hu_plane (hper_transfer u hu)
  let shapes : Finset (Finset Cell) :=
    (Finset.range 4).image fun k => (s.map fun x => turns k x).toFinset
  have hTL_shape : ∀ A ∈ T_L, ∃ S ∈ shapes, ∃ t : Cell, A = {p + t | p ∈ (S : Set Cell)} := by
    intro A hA
    obtain ⟨k, t, hk, rfl⟩ := hTL_sub A hA
    refine ⟨(s.map fun x => turns k x).toFinset,
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩, t, ?_⟩
    ext c
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨turns k x, ⟨x, hx, rfl⟩, add_comm _ _⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, add_comm _ _⟩
  obtain ⟨T_L', hTL'_trans, hTL'_tile, wv, hdet_w, hwu', hwv'⟩ :=
    FourKey.double_period_of_single_period hTL_shape hTL_tile hwu_ne hwu
  have hTL'_sub : ∀ A ∈ T_L', ∃ (k : ℕ) (t : Cell), k < 4 ∧ A = {t + turns k x | x ∈ s} := by
    intro A hA
    obtain ⟨B, hB, t₂, rfl⟩ := hTL'_trans A hA
    obtain ⟨k, t₁, hk, rfl⟩ := hTL_sub B hB
    refine ⟨k, t₁ + t₂, hk, ?_⟩
    ext c
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨t₁ + turns k x, ⟨x, hx, rfl⟩, by abel⟩
  exact hno (periodic_independent_of_set_tiling hTL'_sub hTL'_tile hdet_w hwu' hwv')

/-! ### Real lattice rigid motions and parametric Euclidean main theorems -/

private def rotMap (k : Fin 4) (t : Cell) : Cell → Cell :=
  fun p => t + turns k.val p

private theorem quarterTurn_iterate (k : ℕ) (p : Cell) :
    AbsQuarterTurn^[k] p = turns (k % 4) p := by
  induction k generalizing p with
  | zero => simp [turns]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    rcases p with ⟨x, y⟩
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;>
      simp [show (k + 1) % 4 = (k % 4 + 1) % 4 by omega, h, AbsQuarterTurn, turns, J]

private theorem mem_quarterTurns {f : Cell → Cell} :
    f ∈ AbsLatticeRigidMotions ↔ ∃ k t, f = rotMap k t := by
  constructor
  · rintro ⟨t, k, rfl⟩
    refine ⟨⟨k % 4, Nat.mod_lt _ (by decide)⟩, t, funext fun p => ?_⟩
    simp [rotMap, quarterTurn_iterate]
  · rintro ⟨k, t, rfl⟩
    refine ⟨t, k.val, funext fun p => ?_⟩
    simp [rotMap, quarterTurn_iterate, Nat.mod_eq_of_lt k.isLt]

private def quarterLinear (k : Fin 4) : AbsRealPoint ≃ₗᵢ[ℝ] AbsRealPoint where
  toFun x := WithLp.toLp 2 ![
    match k with | 0 => x 0 | 1 => -x 1 | 2 => -x 0 | 3 => x 1,
    match k with | 0 => x 1 | 1 => x 0 | 2 => -x 1 | 3 => -x 0]
  invFun x := WithLp.toLp 2 ![
    match k with | 0 => x 0 | 1 => x 1 | 2 => -x 0 | 3 => -x 1,
    match k with | 0 => x 1 | 1 => -x 0 | 2 => -x 1 | 3 => x 0]
  left_inv x := by ext i; fin_cases k <;> fin_cases i <;> simp
  right_inv x := by ext i; fin_cases k <;> fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases k <;> fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases k <;> fin_cases i <;> simp
  norm_map' x := by
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    fin_cases k <;> simp [add_comm]

private def latticeMotion (k : Fin 4) (t : Cell) : AbsMotion :=
  (quarterLinear k).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ AbsRealPoint (ofPlane (t.1, t.2)))

private theorem latticeMotion_apply (k : Fin 4) (t : Cell) (x : AbsRealPoint) :
    latticeMotion k t x = ofPlane (t.1, t.2) + quarterLinear k x := rfl

private theorem latticeMotion_mem (k : Fin 4) (t : Cell) :
    latticeMotion k t ∈ AbsRealLatticeRigidMotions := by
  refine ⟨rotMap k t, mem_quarterTurns.mpr ⟨_, _, rfl⟩, fun ⟨x, y⟩ => ?_⟩
  rw [latticeMotion_apply]
  ext i
  fin_cases k <;> fin_cases i <;> simp [AbsToReal, ofPlane, quarterLinear, rotMap, turns, J]

theorem admitsGrid_of_subset {motions : Set AbsMotion}
    (hm : AbsRealLatticeRigidMotions ⊆ motions) :
    FourKey.AdmitsGrid (conjFrame '' motions) := by
  intro k hk t
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · refine ⟨latticeMotion 0 t, hm (latticeMotion_mem 0 t), Homeomorph.ext fun z => ?_⟩
    rw [FourKey.frame_formula, conjFrame_apply, latticeMotion_apply]
    simp [toPlane, ofPlane, half, quarterLinear, Prod.ext_iff]
    constructor <;> ring
  · refine ⟨latticeMotion 1 (t.1 + 1, t.2), hm (latticeMotion_mem 1 _), Homeomorph.ext fun z => ?_⟩
    rw [FourKey.frame_formula, conjFrame_apply, latticeMotion_apply]
    simp [toPlane, ofPlane, half, quarterLinear, Prod.ext_iff]
    constructor <;> ring
  · refine ⟨latticeMotion 2 (t.1 + 1, t.2 + 1), hm (latticeMotion_mem 2 _), Homeomorph.ext fun z => ?_⟩
    rw [FourKey.frame_formula, conjFrame_apply, latticeMotion_apply]
    simp [toPlane, ofPlane, half, quarterLinear, Prod.ext_iff]
    constructor <;> ring
  · refine ⟨latticeMotion 3 (t.1, t.2 + 1), hm (latticeMotion_mem 3 _), Homeomorph.ext fun z => ?_⟩
    rw [FourKey.frame_formula, conjFrame_apply, latticeMotion_apply]
    simp [toPlane, ofPlane, half, quarterLinear, Prod.ext_iff]
    constructor <;> ring

theorem central_real_tiling_coRE_hard_of_source
    (hsrc : LeanWang.CoREHard Source.Problem)
    (motions : Set AbsMotion) (hm : AbsRealLatticeRigidMotions ⊆ motions) :
    LeanWang.CoREHard fun P : AbsPrototile =>
      AbsCentrallySymmetric P ∧ AbsRealTiles P motions := by
  obtain ⟨f, hf, hok⟩ := Mask.symmetric_reduction
  intro α _ p hp
  refine (hsrc p hp).trans
    ⟨fun i => FourKey.replace (f i), FourKey.replace_pr.to_comp.comp hf, fun i => ?_⟩
  have hsym : AbsCentrallySymmetric (FourKey.replace (f i)) :=
    ⟨(59, 59), FourKey.central (c := (1, 1)) (hok i).2.2⟩
  have hiff : Source.Problem i ↔ AbsRealTiles (FourKey.replace (f i)) motions :=
    (hok i).1.trans ((FourKey.euclidean (admitsGrid_of_subset hm) (f i)).trans
      (realTiles_iff_planeTiles _ motions).symm)
  exact ⟨fun hi => ⟨hsym, hiff.mp hi⟩, fun h => hiff.mpr h.2⟩

theorem real_tiling_coRE_complete_of_source
    (hsrc : LeanWang.CoREHard Source.Problem)
    (motions : Set AbsMotion) (hm : AbsRealLatticeRigidMotions ⊆ motions)
    (ht : AbsTranslationInvariant motions) :
    LeanWang.CoREComplete fun P : AbsPrototile => AbsRealTiles P motions := by
  refine ⟨realTiles_coRE ht, ?_⟩
  obtain ⟨f, hf, hok⟩ := Mask.symmetric_reduction
  intro α _ p hp
  exact (hsrc p hp).trans
    ⟨fun i => FourKey.replace (f i), FourKey.replace_pr.to_comp.comp hf, fun i =>
      (hok i).1.trans ((FourKey.euclidean (admitsGrid_of_subset hm) (f i)).trans
        (realTiles_iff_planeTiles _ motions).symm)⟩

theorem central_real_tiling_coRE_complete_of_source
    (hsrc : LeanWang.CoREHard Source.Problem)
    (hcs : ComputablePred AbsCentrallySymmetric)
    (motions : Set AbsMotion) (hm : AbsRealLatticeRigidMotions ⊆ motions)
    (ht : AbsTranslationInvariant motions) :
    LeanWang.CoREComplete fun P : AbsPrototile =>
      AbsCentrallySymmetric P ∧ AbsRealTiles P motions := by
  refine ⟨?_, central_real_tiling_coRE_hard_of_source hsrc motions hm⟩
  rcases hcs with ⟨dec, hdec⟩
  let _ : DecidablePred AbsCentrallySymmetric := dec
  have hpart : Partrec fun a : AbsPrototile =>
      cond (decide (AbsCentrallySymmetric a))
        (Part.assert (¬ AbsRealTiles a motions) fun _ => Part.some ()) (Part.some ()) :=
    Partrec.cond hdec (realTiles_coRE ht) (Computable.const ()).partrec
  refine (Partrec.dom_re hpart).of_eq fun a => ?_
  by_cases ha : AbsCentrallySymmetric a <;> simp [ha, Part.assert]

theorem real_aperiodic_part_of_central {s : Shape}
    (htiles : OneTile.Tiles s) (hno : ¬ Periodic.Independent s) :
    AbsRealTiles (FourKey.replace s) AbsRealLatticeRigidMotions ∧
      ∀ T ⊆ AbsRealPlacements (FourKey.replace s) Set.univ,
        AbsIsRealTiling T → ∀ v ≠ 0, ¬ AbsIsRealPeriod T v := by
  refine ⟨(realTiles_iff_planeTiles _ _).mpr
      ((FourKey.euclidean (admitsGrid_of_subset Set.Subset.rfl) s).mp htiles),
    fun _ hsub htil => real_no_period hno hsub htil⟩

end

end OneTile.RealBridge
