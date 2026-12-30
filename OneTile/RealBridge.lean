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

/-! ### Two-tile translational equivalence in `ℝ²` -/

def AbsLatticeTranslations : Set (AbsPoint → AbsPoint) :=
  {(v + ·) | v : AbsPoint}

def AbsTransTilesPair (P₁ P₂ : AbsPrototile) : Prop :=
  ∃ T ⊆ {{f p | p ∈ P₁} | f ∈ AbsLatticeTranslations} ∪
      {{f p | p ∈ P₂} | f ∈ AbsLatticeTranslations},
    ∀ z : AbsPoint, ∃! A ∈ T, z ∈ A

def AbsRealTranslations : Set AbsMotion :=
  {f | ∃ v : AbsRealPoint, ∀ p, f p = p + v}

def AbsRealQuarterTurns : Set AbsMotion :=
  {f | ∃ g ∈ AbsRealLatticeRigidMotions, ∃ v : AbsRealPoint, ∀ p, f p = g p + v}

def AbsRealTransTilesPair (P₁ P₂ : AbsPrototile) : Prop :=
  ∃ T ⊆ AbsRealPlacements P₁ AbsRealTranslations ∪
      AbsRealPlacements P₂ AbsRealTranslations,
    AbsIsRealTiling T

private theorem motion_ext_basis {f g : AbsMotion}
    (h0 : f (AbsToReal (0, 0)) = g (AbsToReal (0, 0)))
    (h1 : f (AbsToReal (1, 0)) = g (AbsToReal (1, 0)))
    (h2 : f (AbsToReal (0, 1)) = g (AbsToReal (0, 1))) : f = g := by
  apply AffineIsometryEquiv.ext
  intro x
  let e₀ : AbsRealPoint := AbsToReal (1, 0)
  let e₁ : AbsRealPoint := AbsToReal (0, 1)
  have hz : AbsToReal (0, 0) = 0 := by ext i; fin_cases i <;> simp [AbsToReal]
  have h0' : f 0 = g 0 := by simpa [hz] using h0
  have hx : x = x 0 • e₀ + x 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁, AbsToReal]
  have hlin (m : AbsMotion) (y : AbsRealPoint) : m y = m.linearIsometryEquiv y + m 0 := by
    simpa [vadd_eq_add] using m.map_vadd 0 y
  have hle₀ : f.linearIsometryEquiv e₀ = g.linearIsometryEquiv e₀ := by
    have hf := hlin f e₀; have hg := hlin g e₀
    rw [h1, h0'] at hf; exact add_right_cancel (hf.symm.trans hg)
  have hle₁ : f.linearIsometryEquiv e₁ = g.linearIsometryEquiv e₁ := by
    have hf := hlin f e₁; have hg := hlin g e₁
    rw [h2, h0'] at hf; exact add_right_cancel (hf.symm.trans hg)
  rw [hlin f x, hlin g x, hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    hle₀, hle₁, h0']

private theorem mem_realLatticeRigidMotions {g : AbsMotion}
    (hg : g ∈ AbsRealLatticeRigidMotions) :
    ∃ k : Fin 4, ∃ t : Cell, g = latticeMotion k t := by
  obtain ⟨g₀, hg₀, hagree⟩ := hg
  obtain ⟨k, t, rfl⟩ := mem_quarterTurns.mp hg₀
  refine ⟨k, t, motion_ext_basis ?_ ?_ ?_⟩ <;>
  · rw [hagree, latticeMotion_apply]
    ext i
    fin_cases k <;> fin_cases i <;> simp [AbsToReal, ofPlane, quarterLinear, rotMap, turns, J]

private def realShiftMotion (v : AbsRealPoint) : AbsMotion :=
  AffineIsometryEquiv.constVAdd ℝ AbsRealPoint v

private theorem realShiftMotion_apply (v x : AbsRealPoint) :
    realShiftMotion v x = x + v := by
  change v + x = x + v
  exact add_comm v x

private theorem realShiftMotion_mem (v : AbsRealPoint) :
    realShiftMotion v ∈ AbsRealTranslations :=
  ⟨v, fun p => realShiftMotion_apply v p⟩

theorem realLatticeRigidMotions_subset_realQuarterTurns :
    AbsRealLatticeRigidMotions ⊆ AbsRealQuarterTurns :=
  fun g hg => ⟨g, hg, 0, fun p => by simp⟩

theorem realQuarterTurns_translationInvariant :
    AbsTranslationInvariant AbsRealQuarterTurns := by
  rintro f ⟨g, hg, v, hfg⟩ w
  refine ⟨f.trans (realShiftMotion w), ⟨g, hg, v + w, fun p => ?_⟩, fun p => ?_⟩
  · change realShiftMotion w (f p) = g p + (v + w)
    rw [realShiftMotion_apply, hfg, add_assoc]
  · change realShiftMotion w (f p) = f p + w
    exact realShiftMotion_apply w (f p)

theorem central_real_placements_eq_trans_pair {P : AbsPrototile}
    (hP : AbsCentrallySymmetric P) :
    AbsRealPlacements P AbsRealQuarterTurns =
      AbsRealPlacements P AbsRealTranslations ∪
      AbsRealPlacements (P.map AbsQuarterTurn) AbsRealTranslations := by
  obtain ⟨c, hc⟩ := hP
  ext A
  constructor
  · rintro ⟨f, ⟨g, hg, v, hfg⟩, rfl⟩
    obtain ⟨k, t, rfl⟩ := mem_realLatticeRigidMotions hg
    have hf_apply (x : AbsRealPoint) : f x = ofPlane (t.1, t.2) + quarterLinear k x + v := by
      rw [hfg, latticeMotion_apply]
    fin_cases k
    · left
      let w : AbsRealPoint := ofPlane (t.1, t.2) + v
      refine ⟨realShiftMotion w, realShiftMotion_mem w, ?_⟩
      ext q
      simp only [Set.mem_ofPred_eq, realShiftMotion_apply, hf_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        ext i; fin_cases i <;> simp [w, ofPlane, quarterLinear] <;> ring
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        ext i; fin_cases i <;> simp [w, ofPlane, quarterLinear] <;> ring
    · right
      let w : AbsRealPoint := ofPlane ((t.1 - 1 : ℤ), t.2) + v
      refine ⟨realShiftMotion w, realShiftMotion_mem w, ?_⟩
      ext q
      simp only [Set.mem_ofPred_eq, realShiftMotion_apply, hf_apply]
      constructor
      · rintro ⟨y, ⟨_, hmem, hbox⟩, rfl⟩
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hmem
        have h0 := hbox 0; have h1 := hbox 1
        change ((-b : ℤ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((-b : ℤ) : ℝ) + 1 at h0
        change (a : ℝ) ≤ y 1 ∧ y 1 ≤ (a : ℝ) + 1 at h1
        rw [Int.cast_neg] at h0
        let x : AbsRealPoint := ofPlane (y 1, -(y 0) + 1)
        refine ⟨x, ⟨(a, b), hab, fun i => ?_⟩, ?_⟩
        · fin_cases i
          · change (a : ℝ) ≤ x 0 ∧ x 0 ≤ (a : ℝ) + 1; simp [x, ofPlane]; constructor <;> linarith
          · change (b : ℝ) ≤ x 1 ∧ x 1 ≤ (b : ℝ) + 1; simp [x, ofPlane]; constructor <;> linarith
        · ext i; fin_cases i <;> simp [x, w, ofPlane, quarterLinear] <;> ring
      · rintro ⟨x, ⟨⟨a, b⟩, hab, hbox⟩, rfl⟩
        have h0 := hbox 0; have h1 := hbox 1
        change (a : ℝ) ≤ x 0 ∧ x 0 ≤ (a : ℝ) + 1 at h0
        change (b : ℝ) ≤ x 1 ∧ x 1 ≤ (b : ℝ) + 1 at h1
        let y : AbsRealPoint := ofPlane (-(x 1) + 1, x 0)
        refine ⟨y, ⟨(-b, a), List.mem_map.mpr ⟨(a, b), hab, rfl⟩, fun i => ?_⟩, ?_⟩
        · fin_cases i
          · change ((-b : ℤ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((-b : ℤ) : ℝ) + 1
            simp [y, ofPlane]; constructor <;> linarith
          · change (a : ℝ) ≤ y 1 ∧ y 1 ≤ (a : ℝ) + 1; simp [y, ofPlane]; constructor <;> linarith
        · ext i; fin_cases i <;> simp [y, w, ofPlane, quarterLinear] <;> ring
    · left
      let w : AbsRealPoint := ofPlane ((t.1 - c.1 - 1 : ℤ), (t.2 - c.2 - 1 : ℤ)) + v
      refine ⟨realShiftMotion w, realShiftMotion_mem w, ?_⟩
      ext q
      simp only [Set.mem_ofPred_eq, realShiftMotion_apply, hf_apply]
      constructor
      · rintro ⟨y, ⟨⟨a, b⟩, hab, hbox⟩, rfl⟩
        have h0 := hbox 0; have h1 := hbox 1
        change (a : ℝ) ≤ y 0 ∧ y 0 ≤ (a : ℝ) + 1 at h0
        change (b : ℝ) ≤ y 1 ∧ y 1 ≤ (b : ℝ) + 1 at h1
        have hsym : (c.1 - a, c.2 - b) ∈ P := (hc (a, b)).mpr hab
        let x : AbsRealPoint := ofPlane ((c.1 : ℝ) + 1 - y 0, (c.2 : ℝ) + 1 - y 1)
        refine ⟨x, ⟨(c.1 - a, c.2 - b), hsym, fun i => ?_⟩, ?_⟩
        · fin_cases i
          · change ((c.1 - a : ℤ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((c.1 - a : ℤ) : ℝ) + 1
            simp [x, ofPlane]; constructor <;> linarith
          · change ((c.2 - b : ℤ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((c.2 - b : ℤ) : ℝ) + 1
            simp [x, ofPlane]; constructor <;> linarith
        · ext i; fin_cases i <;> simp [x, w, ofPlane, quarterLinear] <;> ring
      · rintro ⟨x, ⟨⟨a, b⟩, hab, hbox⟩, rfl⟩
        have h0 := hbox 0; have h1 := hbox 1
        change (a : ℝ) ≤ x 0 ∧ x 0 ≤ (a : ℝ) + 1 at h0
        change (b : ℝ) ≤ x 1 ∧ x 1 ≤ (b : ℝ) + 1 at h1
        have hsym : (c.1 - a, c.2 - b) ∈ P := (hc (a, b)).mpr hab
        let y : AbsRealPoint := ofPlane ((c.1 : ℝ) + 1 - x 0, (c.2 : ℝ) + 1 - x 1)
        refine ⟨y, ⟨(c.1 - a, c.2 - b), hsym, fun i => ?_⟩, ?_⟩
        · fin_cases i
          · change ((c.1 - a : ℤ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((c.1 - a : ℤ) : ℝ) + 1
            simp [y, ofPlane]; constructor <;> linarith
          · change ((c.2 - b : ℤ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((c.2 - b : ℤ) : ℝ) + 1
            simp [y, ofPlane]; constructor <;> linarith
        · ext i; fin_cases i <;> simp [y, w, ofPlane, quarterLinear] <;> ring
    · right
      let w : AbsRealPoint := ofPlane ((t.1 + c.2 : ℤ), (t.2 - c.1 - 1 : ℤ)) + v
      refine ⟨realShiftMotion w, realShiftMotion_mem w, ?_⟩
      ext q
      simp only [Set.mem_ofPred_eq, realShiftMotion_apply, hf_apply]
      constructor
      · rintro ⟨y, ⟨_, hmem, hbox⟩, rfl⟩
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hmem
        have h0 := hbox 0; have h1 := hbox 1
        change ((-b : ℤ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((-b : ℤ) : ℝ) + 1 at h0
        change (a : ℝ) ≤ y 1 ∧ y 1 ≤ (a : ℝ) + 1 at h1
        rw [Int.cast_neg] at h0
        have hsym : (c.1 - a, c.2 - b) ∈ P := (hc (a, b)).mpr hab
        let x : AbsRealPoint := ofPlane ((c.1 : ℝ) + 1 - y 1, (c.2 : ℝ) + y 0)
        refine ⟨x, ⟨(c.1 - a, c.2 - b), hsym, fun i => ?_⟩, ?_⟩
        · fin_cases i
          · change ((c.1 - a : ℤ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((c.1 - a : ℤ) : ℝ) + 1
            simp [x, ofPlane]; constructor <;> linarith
          · change ((c.2 - b : ℤ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((c.2 - b : ℤ) : ℝ) + 1
            simp [x, ofPlane]; constructor <;> linarith
        · ext i; fin_cases i <;> simp [x, w, ofPlane, quarterLinear] <;> ring
      · rintro ⟨x, ⟨⟨a, b⟩, hab, hbox⟩, rfl⟩
        have h0 := hbox 0; have h1 := hbox 1
        change (a : ℝ) ≤ x 0 ∧ x 0 ≤ (a : ℝ) + 1 at h0
        change (b : ℝ) ≤ x 1 ∧ x 1 ≤ (b : ℝ) + 1 at h1
        have hsym : (c.1 - a, c.2 - b) ∈ P := (hc (a, b)).mpr hab
        let y : AbsRealPoint := ofPlane (x 1 - (c.2 : ℝ), (c.1 : ℝ) + 1 - x 0)
        refine ⟨y, ⟨(-(c.2 - b), c.1 - a), List.mem_map.mpr ⟨(c.1 - a, c.2 - b), hsym, rfl⟩,
          fun i => ?_⟩, ?_⟩
        · fin_cases i
          · change ((-(c.2 - b) : ℤ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((-(c.2 - b) : ℤ) : ℝ) + 1
            simp [y, ofPlane]; constructor <;> linarith
          · change ((c.1 - a : ℤ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((c.1 - a : ℤ) : ℝ) + 1
            simp [y, ofPlane]; constructor <;> linarith
        · ext i; fin_cases i <;> simp [y, w, ofPlane, quarterLinear] <;> ring
  · rintro (⟨f, ⟨v, hfv⟩, rfl⟩ | ⟨f, ⟨v, hfv⟩, rfl⟩)
    · refine ⟨f, ⟨latticeMotion 0 (0, 0), latticeMotion_mem 0 (0, 0), v, fun p => ?_⟩, rfl⟩
      rw [hfv, latticeMotion_apply]
      ext i; fin_cases i <;> simp [ofPlane, quarterLinear]
    · let g : AbsMotion := latticeMotion 1 (1, 0)
      let f' : AbsMotion := g.trans (realShiftMotion v)
      refine ⟨f', ⟨g, latticeMotion_mem 1 (1, 0), v, fun p => realShiftMotion_apply v (g p)⟩, ?_⟩
      ext q
      simp only [Set.mem_ofPred_eq, hfv]
      constructor
      · rintro ⟨x, ⟨⟨a, b⟩, hab, hbox⟩, rfl⟩
        have h0 := hbox 0; have h1 := hbox 1
        change (a : ℝ) ≤ x 0 ∧ x 0 ≤ (a : ℝ) + 1 at h0
        change (b : ℝ) ≤ x 1 ∧ x 1 ≤ (b : ℝ) + 1 at h1
        let y : AbsRealPoint := ofPlane (-(x 1) + 1, x 0)
        refine ⟨y, ⟨(-b, a), List.mem_map.mpr ⟨(a, b), hab, rfl⟩, fun i => ?_⟩, ?_⟩
        · fin_cases i
          · change ((-b : ℤ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((-b : ℤ) : ℝ) + 1
            simp [y, ofPlane]; constructor <;> linarith
          · change (a : ℝ) ≤ y 1 ∧ y 1 ≤ (a : ℝ) + 1; simp [y, ofPlane]; constructor <;> linarith
        · change y + v = realShiftMotion v (g x)
          rw [realShiftMotion_apply]
          ext i; fin_cases i <;> simp [g, latticeMotion_apply, y, ofPlane, quarterLinear, add_comm]
      · rintro ⟨y, ⟨_, hmem, hbox⟩, rfl⟩
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hmem
        have h0 := hbox 0; have h1 := hbox 1
        change ((-b : ℤ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((-b : ℤ) : ℝ) + 1 at h0
        change (a : ℝ) ≤ y 1 ∧ y 1 ≤ (a : ℝ) + 1 at h1
        rw [Int.cast_neg] at h0
        let x : AbsRealPoint := ofPlane (y 1, -(y 0) + 1)
        refine ⟨x, ⟨(a, b), hab, fun i => ?_⟩, ?_⟩
        · fin_cases i
          · change (a : ℝ) ≤ x 0 ∧ x 0 ≤ (a : ℝ) + 1; simp [x, ofPlane]; constructor <;> linarith
          · change (b : ℝ) ≤ x 1 ∧ x 1 ≤ (b : ℝ) + 1; simp [x, ofPlane]; constructor <;> linarith
        · change realShiftMotion v (g x) = y + v
          rw [realShiftMotion_apply]
          ext i; fin_cases i <;> simp [g, latticeMotion_apply, x, ofPlane, quarterLinear]

private def gridLines (v : AbsRealPoint) : Set AbsRealPoint :=
  {x | (∃ m : ℤ, x 0 = v 0 + m) ∨ (∃ n : ℤ, x 1 = v 1 + n)}

private theorem volume_coord_eq_zero (i : Fin 2) (c : ℝ) :
    MeasureTheory.volume {x : AbsRealPoint | x i = c} = 0 := by
  have hmp : MeasureTheory.MeasurePreserving
      (fun x : AbsRealPoint => (x 0, x 1)) MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  fin_cases i
  · change MeasureTheory.volume {x : AbsRealPoint | x 0 = c} = 0
    have hpre : {x : AbsRealPoint | x 0 = c} =
        (fun x : AbsRealPoint => (x 0, x 1)) ⁻¹' (({c} : Set ℝ) ×ˢ Set.univ) := by
      ext x; simp
    rw [hpre, hmp.measure_preimage (MeasurableSet.prod (measurableSet_singleton c) MeasurableSet.univ).nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    simp
  · change MeasureTheory.volume {x : AbsRealPoint | x 1 = c} = 0
    have hpre : {x : AbsRealPoint | x 1 = c} =
        (fun x : AbsRealPoint => (x 0, x 1)) ⁻¹' (Set.univ ×ˢ ({c} : Set ℝ)) := by
      ext x; simp
    rw [hpre, hmp.measure_preimage (MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton c)).nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    simp

private theorem volume_gridLines (v : AbsRealPoint) :
    MeasureTheory.volume (gridLines v) = 0 := by
  have hsub : gridLines v =
      (⋃ m : ℤ, {x : AbsRealPoint | x 0 = v 0 + m}) ∪
      (⋃ n : ℤ, {x : AbsRealPoint | x 1 = v 1 + n}) := by
    ext x; simp [gridLines]
  rw [hsub]
  refine MeasureTheory.measure_union_null ?_ ?_
  · exact MeasureTheory.measure_iUnion_null fun m => volume_coord_eq_zero 0 (v 0 + m)
  · exact MeasureTheory.measure_iUnion_null fun n => volume_coord_eq_zero 1 (v 1 + n)

private theorem volume_open_unit_box_pos (w : AbsRealPoint) :
    0 < MeasureTheory.volume {x : AbsRealPoint | ∀ i, w i < x i ∧ x i < w i + 1} := by
  have hopen : IsOpen {x : AbsRealPoint | ∀ i, w i < x i ∧ x i < w i + 1} := by
    have heq : {x : AbsRealPoint | ∀ i, w i < x i ∧ x i < w i + 1} =
        ⋂ i : Fin 2, {x : AbsRealPoint | w i < x i} ∩ {x : AbsRealPoint | x i < w i + 1} := by
      ext x; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
    · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
    · exact isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i) continuous_const
  refine hopen.measure_pos MeasureTheory.volume ⟨w + half, fun i => ?_⟩
  fin_cases i <;> simp [half] <;> norm_num

private theorem int_in_unit_interval_iff {r : ℝ} (hnot : ∀ m : ℤ, r ≠ m) (k : ℤ) :
    (r ≤ k ∧ (k : ℝ) ≤ r + 1) ↔ k = ⌈r⌉ := by
  have hlt : (⌈r⌉ : ℝ) - 1 < r := by linarith [Int.ceil_lt_add_one r]
  have hgt : r < (⌈r⌉ : ℝ) := lt_of_le_of_ne (Int.le_ceil r) (hnot ⌈r⌉)
  constructor
  · rintro ⟨h1, h2⟩
    have hlo' : ((⌈r⌉ - 1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have hhi' : (k : ℝ) < ((⌈r⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hlo : ⌈r⌉ - 1 < k := Int.cast_lt.mp hlo'
    have hhi : k < ⌈r⌉ + 1 := Int.cast_lt.mp hhi'
    omega
  · rintro rfl
    exact ⟨le_of_lt hgt, by linarith⟩

theorem realTransTilesPair_iff_transTilesPair (P₁ P₂ : AbsPrototile) :
    AbsRealTransTilesPair P₁ P₂ ↔ AbsTransTilesPair P₁ P₂ := by
  classical
  constructor
  · rintro ⟨T, hTsub, hT⟩
    let T₀ : Set (Set AbsRealPoint) := {A ∈ T | A.Nonempty}
    have hT₀ : AbsIsRealTiling T₀ := by
      filter_upwards [hT] with x hx
      obtain ⟨A, ⟨hA, hxA⟩, hu⟩ := hx
      exact ⟨A, ⟨⟨hA, ⟨x, hxA⟩⟩, hxA⟩, fun B ⟨⟨hB, _⟩, hxB⟩ => hu B ⟨hB, hxB⟩⟩
    have hT₀sub : ∀ A ∈ T₀, ∃ (b : Bool) (v : AbsRealPoint),
        A = {x + v | x ∈ AbsSolid (if b then P₂ else P₁)} := by
      rintro A ⟨hA, _⟩
      rcases hTsub hA with ⟨f, ⟨v, hfv⟩, rfl⟩ | ⟨f, ⟨v, hfv⟩, rfl⟩
      · refine ⟨false, v, ?_⟩; ext q; simp [hfv]
      · refine ⟨true, v, ?_⟩; ext q; simp [hfv]
    let bOf : T₀ → Bool := fun A => Classical.choose (hT₀sub A.1 A.2)
    let vOf : T₀ → AbsRealPoint := fun A => Classical.choose (Classical.choose_spec (hT₀sub A.1 A.2))
    have hAv (A : T₀) : A.1 = {x + vOf A | x ∈ AbsSolid (if bOf A then P₂ else P₁)} :=
      Classical.choose_spec (Classical.choose_spec (hT₀sub A.1 A.2))
    have hbad : MeasureTheory.volume {x : AbsRealPoint | ¬ ∃! A ∈ T₀, x ∈ A} = 0 :=
      MeasureTheory.ae_iff.mp hT₀
    have hopen_sub (A : T₀) : ∃ w : AbsRealPoint,
        {x : AbsRealPoint | ∀ i, w i < x i ∧ x i < w i + 1} ⊆ A.1 := by
      obtain ⟨q, hq⟩ := A.2.2
      rw [hAv A] at hq
      obtain ⟨_, ⟨p, hp, _⟩, _⟩ := hq
      refine ⟨AbsToReal p + vOf A, fun x hx => ?_⟩
      rw [hAv A]
      refine ⟨x - vOf A, ⟨p, hp, fun i => ?_⟩, sub_add_cancel x (vOf A)⟩
      have hi := hx i
      simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
      constructor <;> linarith
    have hT₀_count : T₀.Countable := by
      have hrat (A : T₀) : ∃ q : ℚ × ℚ,
          ofPlane (q.1, q.2) ∈ interior A.1 := by
        obtain ⟨w, hw⟩ := hopen_sub A
        obtain ⟨q0, hq0l, hq0r⟩ := exists_rat_btwn (show w 0 < w 0 + 1 by linarith)
        obtain ⟨q1, hq1l, hq1r⟩ := exists_rat_btwn (show w 1 < w 1 + 1 by linarith)
        refine ⟨(q0, q1), ?_⟩
        have hopen : IsOpen {x : AbsRealPoint | ∀ i, w i < x i ∧ x i < w i + 1} := by
          have heq : {x : AbsRealPoint | ∀ i, w i < x i ∧ x i < w i + 1} =
              ⋂ i : Fin 2, {x : AbsRealPoint | w i < x i} ∩ {x : AbsRealPoint | x i < w i + 1} := by
            ext x; simp
          rw [heq]
          refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
          · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
          · exact isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i) continuous_const
        refine (interior_maximal hw hopen) ?_
        intro i; fin_cases i <;> simp [ofPlane, hq0l, hq0r, hq1l, hq1r]
      let qOf : T₀ → ℚ × ℚ := fun A => Classical.choose (hrat A)
      have hqOf (A : T₀) : ofPlane ((qOf A).1, (qOf A).2) ∈ interior A.1 :=
        Classical.choose_spec (hrat A)
      have hinj : Function.Injective qOf := by
        intro A B hAB
        by_contra hne
        have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
        have hopen : IsOpen (interior A.1 ∩ interior B.1) := isOpen_interior.inter isOpen_interior
        have hne_inter : (interior A.1 ∩ interior B.1).Nonempty :=
          ⟨ofPlane ((qOf A).1, (qOf A).2), hqOf A, by rw [hAB]; exact hqOf B⟩
        have hpos : 0 < MeasureTheory.volume (interior A.1 ∩ interior B.1) :=
          hopen.measure_pos MeasureTheory.volume hne_inter
        have hsub : interior A.1 ∩ interior B.1 ⊆ {x : AbsRealPoint | ¬ ∃! C ∈ T₀, x ∈ C} := by
          rintro x ⟨hxA, hxB⟩ ⟨C, _, hC⟩
          have hCA := hC A.1 ⟨A.2, interior_subset hxA⟩
          have hCB := hC B.1 ⟨B.2, interior_subset hxB⟩
          exact hne1 (hCA.trans hCB.symm)
        have hzero : MeasureTheory.volume (interior A.1 ∩ interior B.1) = 0 :=
          MeasureTheory.measure_mono_null hsub hbad
        exact ne_of_gt hpos hzero
      have : Countable T₀ := Function.Injective.countable hinj
      exact Set.countable_coe_iff.mp this
    have : Countable T₀ := Set.countable_coe_iff.mpr hT₀_count
    let B : Set AbsRealPoint :=
      {x : AbsRealPoint | ¬ ∃! A ∈ T₀, x ∈ A} ∪ ⋃ A : T₀, gridLines (vOf A)
    have hB_zero : MeasureTheory.volume B = 0 :=
      MeasureTheory.measure_union_null hbad
        (MeasureTheory.measure_iUnion_null fun A => volume_gridLines (vOf A))
    let B' : Set AbsRealPoint := ⋃ z : AbsPoint, (fun x : AbsRealPoint => x + AbsToReal z) ⁻¹' B
    have hB'_zero : MeasureTheory.volume B' = 0 := by
      refine MeasureTheory.measure_iUnion_null fun z => ?_
      have hmp := MeasureTheory.measurePreserving_add_right
        (MeasureTheory.volume : MeasureTheory.Measure AbsRealPoint) (AbsToReal z)
      rw [hmp.measure_preimage (MeasureTheory.NullMeasurableSet.of_null hB_zero)]
      exact hB_zero
    have huniv_ne : (MeasureTheory.volume (Set.univ : Set AbsRealPoint)) ≠ 0 := by
      intro h0
      have hpos := volume_open_unit_box_pos 0
      exact ne_of_gt hpos (MeasureTheory.measure_mono_null (Set.subset_univ _) h0)
    have hex : ∃ x₀ : AbsRealPoint, x₀ ∉ B' := by
      by_contra hall
      push Not at hall
      have : B' = Set.univ := Set.eq_univ_iff_forall.mpr hall
      rw [this] at hB'_zero
      exact huniv_ne hB'_zero
    obtain ⟨x₀, hx₀⟩ := hex
    have hx₀_good (z : AbsPoint) : ∃! A ∈ T₀, x₀ + AbsToReal z ∈ A := by
      by_contra hnot
      exact hx₀ (Set.mem_iUnion.mpr ⟨z, Or.inl hnot⟩)
    have hx₀_nongrid (A : T₀) :
        (∀ m : ℤ, (vOf A) 0 - x₀ 0 ≠ m) ∧ (∀ n : ℤ, (vOf A) 1 - x₀ 1 ≠ n) := by
      constructor
      · intro m hm
        apply hx₀
        refine Set.mem_iUnion.mpr ⟨(0, 0), Or.inr (Set.mem_iUnion.mpr ⟨A, Or.inl ⟨-m, ?_⟩⟩)⟩
        have hz : AbsToReal (0, 0) 0 = 0 := by simp [AbsToReal]
        simp only [PiLp.add_apply, hz, add_zero, Int.cast_neg]
        linarith
      · intro n hn
        apply hx₀
        refine Set.mem_iUnion.mpr ⟨(0, 0), Or.inr (Set.mem_iUnion.mpr ⟨A, Or.inr ⟨-n, ?_⟩⟩)⟩
        have hz : AbsToReal (0, 0) 1 = 0 := by simp [AbsToReal]
        simp only [PiLp.add_apply, hz, add_zero, Int.cast_neg]
        linarith
    let slice : T₀ → Set AbsPoint := fun A => {z : AbsPoint | x₀ + AbsToReal z ∈ A.1}
    have hslice_eq (A : T₀) :
        let k : AbsPoint := (⌈(vOf A) 0 - x₀ 0⌉, ⌈(vOf A) 1 - x₀ 1⌉)
        slice A = {k + p | p ∈ (if bOf A then P₂ else P₁)} := by
      intro k
      obtain ⟨hn0, hn1⟩ := hx₀_nongrid A
      ext ⟨z1, z2⟩
      simp only [slice, Set.mem_ofPred_eq, hAv A]
      constructor
      · rintro ⟨y, ⟨⟨p1, p2⟩, hp, hbox⟩, hy⟩
        have h0 := hbox 0; have h1 := hbox 1
        have hy0 := congrArg (fun u : AbsRealPoint => u 0) hy
        have hy1 := congrArg (fun u : AbsRealPoint => u 1) hy
        change (p1 : ℝ) ≤ y 0 ∧ y 0 ≤ (p1 : ℝ) + 1 at h0
        change (p2 : ℝ) ≤ y 1 ∧ y 1 ≤ (p2 : ℝ) + 1 at h1
        change y 0 + (vOf A) 0 = x₀ 0 + (z1 : ℝ) at hy0
        change y 1 + (vOf A) 1 = x₀ 1 + (z2 : ℝ) at hy1
        have hz1 : z1 - p1 = ⌈(vOf A) 0 - x₀ 0⌉ := by
          rw [← int_in_unit_interval_iff hn0]
          push_cast; constructor <;> linarith
        have hz2 : z2 - p2 = ⌈(vOf A) 1 - x₀ 1⌉ := by
          rw [← int_in_unit_interval_iff hn1]
          push_cast; constructor <;> linarith
        refine ⟨(p1, p2), hp, Prod.ext ?_ ?_⟩ <;> dsimp [k] <;> omega
      · rintro ⟨⟨p1, p2⟩, hp, hzp⟩
        have hz1 : z1 = ⌈(vOf A) 0 - x₀ 0⌉ + p1 := (Prod.mk.inj hzp).1.symm
        have hz2 : z2 = ⌈(vOf A) 1 - x₀ 1⌉ + p2 := (Prod.mk.inj hzp).2.symm
        have hb0 := (int_in_unit_interval_iff hn0 ⌈(vOf A) 0 - x₀ 0⌉).mpr rfl
        have hb1 := (int_in_unit_interval_iff hn1 ⌈(vOf A) 1 - x₀ 1⌉).mpr rfl
        refine ⟨x₀ + AbsToReal (z1, z2) - vOf A, ⟨(p1, p2), hp, fun i => ?_⟩,
          sub_add_cancel _ _⟩
        fin_cases i
        · change (p1 : ℝ) ≤ x₀ 0 + (z1 : ℝ) - (vOf A) 0 ∧ x₀ 0 + (z1 : ℝ) - (vOf A) 0 ≤ (p1 : ℝ) + 1
          rw [hz1, Int.cast_add]; constructor <;> linarith
        · change (p2 : ℝ) ≤ x₀ 1 + (z2 : ℝ) - (vOf A) 1 ∧ x₀ 1 + (z2 : ℝ) - (vOf A) 1 ≤ (p2 : ℝ) + 1
          rw [hz2, Int.cast_add]; constructor <;> linarith
    refine ⟨Set.range slice, ?_, fun z => ?_⟩
    · rintro _ ⟨A, rfl⟩
      rw [hslice_eq A]
      cases hb : bOf A
      · left; exact ⟨((⌈(vOf A) 0 - x₀ 0⌉, ⌈(vOf A) 1 - x₀ 1⌉) + ·), ⟨_, rfl⟩, by simp⟩
      · right; exact ⟨((⌈(vOf A) 0 - x₀ 0⌉, ⌈(vOf A) 1 - x₀ 1⌉) + ·), ⟨_, rfl⟩, by simp⟩
    · obtain ⟨A, ⟨hA, hzA⟩, huniq⟩ := hx₀_good z
      refine ⟨slice ⟨A, hA⟩, ⟨⟨⟨A, hA⟩, rfl⟩, hzA⟩, ?_⟩
      rintro _ ⟨⟨B, rfl⟩, hzB⟩
      exact congrArg slice (Subtype.ext (huniq B.1 ⟨B.2, hzB⟩))
  · rintro ⟨T, hTsub, hT⟩
    have hT' : ∀ A ∈ T, ∃ (b : Bool) (v : AbsPoint),
        A = {v + p | p ∈ (if b then P₂ else P₁)} := by
      intro A hA
      rcases hTsub hA with ⟨_, ⟨v, rfl⟩, rfl⟩ | ⟨_, ⟨v, rfl⟩, rfl⟩
      · exact ⟨false, v, rfl⟩
      · exact ⟨true, v, rfl⟩
    let lift : T → Set AbsRealPoint := fun A =>
      {q | ∃ p ∈ A.1, ∀ i, AbsToReal p i ≤ q i ∧ q i ≤ AbsToReal p i + 1}
    have hlift_mem (A : T) :
        lift A ∈ AbsRealPlacements P₁ AbsRealTranslations ∪
          AbsRealPlacements P₂ AbsRealTranslations := by
      obtain ⟨b, v, hAv⟩ := hT' A.1 A.2
      have hEq : lift A = {realShiftMotion (AbsToReal v) x |
          x ∈ AbsSolid (if b then P₂ else P₁)} := by
        ext q
        simp only [lift, hAv, Set.mem_ofPred_eq, realShiftMotion_apply, AbsSolid]
        constructor
        · rintro ⟨_, ⟨⟨p1, p2⟩, hp, rfl⟩, hbox⟩
          have h0 := hbox 0; have h1 := hbox 1
          change ((v.1 + p1 : ℤ) : ℝ) ≤ q 0 ∧ q 0 ≤ ((v.1 + p1 : ℤ) : ℝ) + 1 at h0
          change ((v.2 + p2 : ℤ) : ℝ) ≤ q 1 ∧ q 1 ≤ ((v.2 + p2 : ℤ) : ℝ) + 1 at h1
          refine ⟨q - AbsToReal v, ⟨(p1, p2), hp, fun i => ?_⟩, sub_add_cancel _ _⟩
          fin_cases i
          · change (p1 : ℝ) ≤ q 0 - (v.1 : ℝ) ∧ q 0 - (v.1 : ℝ) ≤ (p1 : ℝ) + 1
            push_cast at h0; constructor <;> linarith
          · change (p2 : ℝ) ≤ q 1 - (v.2 : ℝ) ∧ q 1 - (v.2 : ℝ) ≤ (p2 : ℝ) + 1
            push_cast at h1; constructor <;> linarith
        · rintro ⟨x, ⟨⟨p1, p2⟩, hp, hbox⟩, rfl⟩
          have h0 := hbox 0; have h1 := hbox 1
          change (p1 : ℝ) ≤ x 0 ∧ x 0 ≤ (p1 : ℝ) + 1 at h0
          change (p2 : ℝ) ≤ x 1 ∧ x 1 ≤ (p2 : ℝ) + 1 at h1
          refine ⟨v + (p1, p2), ⟨(p1, p2), hp, rfl⟩, fun i => ?_⟩
          fin_cases i
          · change ((v.1 + p1 : ℤ) : ℝ) ≤ x 0 + (v.1 : ℝ) ∧ x 0 + (v.1 : ℝ) ≤ ((v.1 + p1 : ℤ) : ℝ) + 1
            push_cast; constructor <;> linarith
          · change ((v.2 + p2 : ℤ) : ℝ) ≤ x 1 + (v.2 : ℝ) ∧ x 1 + (v.2 : ℝ) ≤ ((v.2 + p2 : ℤ) : ℝ) + 1
            push_cast; constructor <;> linarith
      rw [hEq]
      cases b
      · left; exact ⟨realShiftMotion (AbsToReal v), realShiftMotion_mem _, rfl⟩
      · right; exact ⟨realShiftMotion (AbsToReal v), realShiftMotion_mem _, rfl⟩
    refine ⟨Set.range lift, by rintro _ ⟨A, rfl⟩; exact hlift_mem A, ?_⟩
    have hgrid : ∀ᵐ x : AbsRealPoint ∂MeasureTheory.volume, x ∉ gridLines 0 :=
      MeasureTheory.ae_iff.mpr (by simpa using volume_gridLines 0)
    filter_upwards [hgrid] with x hx
    have hnot0 : ∀ m : ℤ, x 0 ≠ m := fun m hm => hx (Or.inl ⟨m, by simpa using hm⟩)
    have hnot1 : ∀ n : ℤ, x 1 ≠ n := fun n hn => hx (Or.inr ⟨n, by simpa using hn⟩)
    let z : AbsPoint := (⌊x 0⌋, ⌊x 1⌋)
    have hbox_uniq (p : AbsPoint) :
        (∀ i, AbsToReal p i ≤ x i ∧ x i ≤ AbsToReal p i + 1) ↔ p = z := by
      constructor
      · intro h
        have h0 := h 0; have h1 := h 1
        change (p.1 : ℝ) ≤ x 0 ∧ x 0 ≤ (p.1 : ℝ) + 1 at h0
        change (p.2 : ℝ) ≤ x 1 ∧ x 1 ≤ (p.2 : ℝ) + 1 at h1
        have hp0 : p.1 = ⌊x 0⌋ := by
          have hlt0 : (p.1 : ℝ) < x 0 := lt_of_le_of_ne h0.1 (Ne.symm (hnot0 p.1))
          have hlt1 : x 0 < (p.1 : ℝ) + 1 := lt_of_le_of_ne h0.2 (by
            intro he; exact hnot0 (p.1 + 1) (by push_cast; exact he))
          exact (Int.floor_eq_iff.mpr ⟨le_of_lt hlt0, hlt1⟩).symm
        have hp1 : p.2 = ⌊x 1⌋ := by
          have hlt0 : (p.2 : ℝ) < x 1 := lt_of_le_of_ne h1.1 (Ne.symm (hnot1 p.2))
          have hlt1 : x 1 < (p.2 : ℝ) + 1 := lt_of_le_of_ne h1.2 (by
            intro he; exact hnot1 (p.2 + 1) (by push_cast; exact he))
          exact (Int.floor_eq_iff.mpr ⟨le_of_lt hlt0, hlt1⟩).symm
        exact Prod.ext hp0 hp1
      · rintro rfl i
        fin_cases i
        · simp [z, AbsToReal]; exact ⟨Int.floor_le (x 0), le_of_lt (Int.lt_floor_add_one (x 0))⟩
        · simp [z, AbsToReal]; exact ⟨Int.floor_le (x 1), le_of_lt (Int.lt_floor_add_one (x 1))⟩
    obtain ⟨A, ⟨hA, hzA⟩, huniq⟩ := hT z
    refine ⟨lift ⟨A, hA⟩, ⟨⟨⟨A, hA⟩, rfl⟩, ⟨z, hzA, (hbox_uniq z).mpr rfl⟩⟩, ?_⟩
    rintro _ ⟨⟨B, rfl⟩, ⟨p, hpB, hpbox⟩⟩
    obtain rfl := (hbox_uniq p).mp hpbox
    exact congrArg lift (Subtype.ext (huniq B.1 ⟨B.2, hpB⟩))

end

end OneTile.RealBridge
