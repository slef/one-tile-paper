import OneTile.Hardness
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Bridge to `OneTile.Abstract`

`OneTile.Abstract` states the 2D monotile results using minimal self-contained
definitions over `ℤ × ℤ` and `EuclideanSpace ℝ (Fin 2)`. This module connects
those definitions to `OneTile.Hardness` and proves all transferred results,
including co-r.e. membership with lattice reflections, computability of central
symmetry, aperiodicity even with reflections, and the conjugation between
centered-pixel frames and unit-square solids in `ℝ²`.
-/

namespace OneTile.AbstractBridge

open OneTile
open LeanTrominoes.Computability LeanTrominoes.PeriodicSubspaceTiling

/-! ### Public-matching definitions -/

abbrev AbsPoint := ℤ × ℤ
abbrev AbsPrototile := List AbsPoint

def AbsCentrallySymmetric (P : AbsPrototile) : Prop :=
  ∃ c : AbsPoint, ∀ p : AbsPoint, c - p ∈ P ↔ p ∈ P

def AbsQuarterTurn : AbsPoint → AbsPoint := fun (x, y) => (-y, x)

def AbsMirror : AbsPoint → AbsPoint := fun (x, y) => (-x, y)

def AbsLatticeRigidMotions : Set (AbsPoint → AbsPoint) :=
  {(t + ·) ∘ AbsQuarterTurn^[k] | (t : AbsPoint) (k : ℕ)}

def AbsLatticeIsometries : Set (AbsPoint → AbsPoint) :=
  AbsLatticeRigidMotions ∪ {AbsMirror ∘ f | f ∈ AbsLatticeRigidMotions}

def AbsPlacements (P : AbsPrototile) (motions : Set (AbsPoint → AbsPoint)) : Set (Set AbsPoint) :=
  {{f p | p ∈ P} | f ∈ motions}

def AbsIsTiling (T : Set (Set AbsPoint)) : Prop :=
  ∀ z : AbsPoint, ∃! A ∈ T, z ∈ A

def AbsTiles (P : AbsPrototile) (motions : Set (AbsPoint → AbsPoint)) : Prop :=
  ∃ T ⊆ AbsPlacements P motions, AbsIsTiling T

def AbsIsPeriod (T : Set (Set AbsPoint)) (u : AbsPoint) : Prop :=
  ∀ A, A ∈ T ↔ {p + u | p ∈ A} ∈ T

def AbsFullyPeriodic (T : Set (Set AbsPoint)) : Prop :=
  ∃ u v, LinearIndependent ℤ ![u, v] ∧ AbsIsPeriod T u ∧ AbsIsPeriod T v

private def MotionIsTiling (P : AbsPrototile) (T : Set (AbsPoint → AbsPoint)) : Prop :=
  ∀ z : AbsPoint, ∃! f ∈ T, ∃ p ∈ P, f p = z

private def MotionTiles (P : AbsPrototile) (motions : Set (AbsPoint → AbsPoint)) : Prop :=
  ∃ T ⊆ motions, MotionIsTiling P T

private def MotionFullyPeriodic (T : Set (AbsPoint → AbsPoint)) : Prop :=
  ∃ u v, (∀ f, (· + u) ∘ f ∈ T ↔ f ∈ T) ∧
    (∀ f, (· + v) ∘ f ∈ T ↔ f ∈ T) ∧
    LinearIndependent ℤ ![u, v]

abbrev AbsRealPoint := EuclideanSpace ℝ (Fin 2)

def AbsSolid (P : AbsPrototile) : Set AbsRealPoint :=
  {x | ∃ p ∈ P, (p.1 : ℝ) ≤ x 0 ∧ x 0 ≤ p.1 + 1 ∧ (p.2 : ℝ) ≤ x 1 ∧ x 1 ≤ p.2 + 1}

abbrev AbsMotion := AbsRealPoint ≃ᵃⁱ[ℝ] AbsRealPoint

def AbsEmbed (p : AbsPoint) : AbsRealPoint := !₂[p.1, p.2]

def AbsRealLatticeRigidMotions : Set AbsMotion :=
  {f | ∃ g ∈ AbsLatticeRigidMotions, ∀ p, f (AbsEmbed p) = AbsEmbed (g p)}

def AbsRealTiles (P : AbsPrototile) (motions : Set AbsMotion) : Prop :=
  ∃ T ⊆ motions, ∀ᵐ x ∂MeasureTheory.volume,
    ∃! f ∈ T, x ∈ f '' AbsSolid P

/-! ### Lattice tiling equivalences -/

private def rotMap (k : Fin 4) (t : Cell) : Cell → Cell :=
  fun p => t + turns k.val p

private def isoMap (r : Bool) (k : Fin 4) (t : Cell) : Cell → Cell :=
  fun p => t + FourKey.linear r (turns k.val p)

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

private theorem mem_isometries {f : Cell → Cell} :
    f ∈ AbsLatticeIsometries ↔ ∃ b k t, f = isoMap b k t := by
  constructor
  · rintro (hf | ⟨g, hg, rfl⟩)
    · obtain ⟨k, t, rfl⟩ := mem_quarterTurns.mp hf
      exact ⟨false, k, t, rfl⟩
    · obtain ⟨k, t, rfl⟩ := mem_quarterTurns.mp hg
      refine ⟨true, k, AbsMirror t, ?_⟩
      funext ⟨x, y⟩
      simp [AbsMirror, rotMap, isoMap, FourKey.linear, add_comm]
  · rintro ⟨b, k, t, rfl⟩
    cases b
    · exact Or.inl (mem_quarterTurns.mpr ⟨k, t, rfl⟩)
    · right
      refine ⟨rotMap k (AbsMirror t), mem_quarterTurns.mpr ⟨_, _, rfl⟩, ?_⟩
      funext ⟨x, y⟩
      simp [AbsMirror, rotMap, isoMap, FourKey.linear, Prod.ext_iff, add_comm]

private theorem isoMap_inj {r₁ r₂ : Bool} {k₁ k₂ : Fin 4} {t₁ t₂ : Cell}
    (h : isoMap r₁ k₁ t₁ = isoMap r₂ k₂ t₂) : r₁ = r₂ ∧ k₁ = k₂ ∧ t₁ = t₂ := by
  have h0 := congrFun h (0, 0)
  have ht : t₁ = t₂ := by
    cases r₁ <;> cases r₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
      simpa [isoMap, FourKey.linear, turns, J] using h0
  subst ht
  have h1 := congrFun h (1, 0)
  have h2 := congrFun h (0, 1)
  cases r₁ <;> cases r₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp [isoMap, FourKey.linear, turns, J, Prod.ext_iff] at h1 h2 ⊢

private theorem rotMap_inj {k₁ k₂ : Fin 4} {t₁ t₂ : Cell}
    (h : rotMap k₁ t₁ = rotMap k₂ t₂) : k₁ = k₂ ∧ t₁ = t₂ := by
  have h' : isoMap false k₁ t₁ = isoMap false k₂ t₂ := h
  exact (isoMap_inj h').2

private theorem motionTiles_iff_absTiles (P : AbsPrototile) (motions : Set (AbsPoint → AbsPoint)) :
    MotionTiles P motions ↔ AbsTiles P motions := by
  constructor
  · rintro ⟨T, hTsub, hT⟩
    refine ⟨{{f p | p ∈ P} | f ∈ T}, ?_, fun z => ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hTsub hf, rfl⟩
    · obtain ⟨f, ⟨hf, p, hp, hfp⟩, huniq⟩ := hT z
      refine ⟨{f q | q ∈ P}, ⟨⟨f, hf, rfl⟩, p, hp, hfp⟩, ?_⟩
      rintro _ ⟨⟨g, hg, rfl⟩, q, hq, hgq⟩
      have hgf : g = f := huniq g ⟨hg, q, hq, hgq⟩
      subst hgf
      rfl
  · rintro ⟨T, hTsub, hT⟩
    let pick : T → (AbsPoint → AbsPoint) := fun A => Classical.choose (hTsub A.2)
    have hpick_mem (A : T) : pick A ∈ motions := (Classical.choose_spec (hTsub A.2)).1
    have hpick_img (A : T) : {pick A p | p ∈ P} = A.1 := (Classical.choose_spec (hTsub A.2)).2
    refine ⟨Set.range pick, ?_, fun z => ?_⟩
    · rintro _ ⟨A, rfl⟩
      exact hpick_mem A
    · obtain ⟨A, ⟨hA, hzA⟩, huniq⟩ := hT z
      refine ⟨pick ⟨A, hA⟩, ⟨⟨⟨A, hA⟩, rfl⟩, ?_⟩, ?_⟩
      · have : z ∈ {pick ⟨A, hA⟩ p | p ∈ P} := by rw [hpick_img]; exact hzA
        exact this
      · rintro _ ⟨⟨B, rfl⟩, p, hp, hbp⟩
        have hzB : z ∈ B.1 := by rw [← hpick_img B]; exact ⟨p, hp, hbp⟩
        have hBA : B.1 = A := huniq B.1 ⟨B.2, hzB⟩
        exact congrArg pick (Subtype.ext hBA)

private theorem motion_quarterTurns_iff (P : Shape) :
    OneTile.Tiles P ↔ MotionTiles P AbsLatticeRigidMotions := by
  constructor
  · rintro ⟨chosen, h⟩
    let emb : ℕ × Cell → (Cell → Cell) := fun p =>
      rotMap ⟨p.1 % 4, Nat.mod_lt _ (by decide)⟩ p.2
    refine ⟨emb '' {p | p ∈ chosen ∧ p.1 < 4}, ?_, fun z => ?_⟩
    · rintro _ ⟨p, _, rfl⟩
      exact mem_quarterTurns.mpr ⟨_, _, rfl⟩
    · obtain ⟨p, ⟨hp, hk, x, hx, he⟩, hu⟩ := h z
      refine ⟨emb p, ⟨⟨p, ⟨hp, hk⟩, rfl⟩, x, hx, ?_⟩, ?_⟩
      · simpa [emb, rotMap, Nat.mod_eq_of_lt hk] using he
      · rintro _ ⟨⟨q, ⟨hq, hqk⟩, rfl⟩, y, hy, heq⟩
        have hq' : Covers P q z := ⟨hqk, y, hy, by
          simpa [emb, rotMap, Nat.mod_eq_of_lt hqk] using heq⟩
        exact congrArg emb (hu q ⟨hq, hq'⟩)
  · rintro ⟨T, hT, h⟩
    let toMap : ℕ × Cell → (Cell → Cell) := fun p =>
      rotMap ⟨p.1 % 4, Nat.mod_lt _ (by decide)⟩ p.2
    refine ⟨{p | p.1 < 4 ∧ toMap p ∈ T}, fun z => ?_⟩
    obtain ⟨f, ⟨hf, x, hx, he⟩, hu⟩ := h z
    obtain ⟨k, t, hfeq⟩ := mem_quarterTurns.mp (hT hf)
    have hmem : (k.val, t) ∈ {p : ℕ × Cell | p.1 < 4 ∧ toMap p ∈ T} := by
      refine ⟨k.isLt, ?_⟩
      have : toMap (k.val, t) = f := by
        rw [hfeq]; simp [toMap, Nat.mod_eq_of_lt k.isLt]
      rwa [this]
    refine ⟨(k.val, t), ⟨hmem, k.isLt, x, hx, ?_⟩, ?_⟩
    · change rotMap k t x = z
      rw [← hfeq]; exact he
    · rintro ⟨l, u⟩ ⟨⟨hl, hlu⟩, _, y, hy, heq⟩
      have hcov : ∃ p ∈ P, toMap (l, u) p = z :=
        ⟨y, hy, by simpa [toMap, rotMap, Nat.mod_eq_of_lt hl] using heq⟩
      have heqf : rotMap ⟨l % 4, Nat.mod_lt _ (by decide)⟩ u = rotMap k t := by
        rw [← hfeq]; exact hu (toMap (l, u)) ⟨hlu, hcov⟩
      obtain ⟨hkl, htu⟩ := rotMap_inj heqf
      have hlval : l = k.val := by
        have := congrArg Fin.val hkl
        simpa [Nat.mod_eq_of_lt hl] using this
      exact Prod.ext hlval htu

private theorem tiles_quarterTurns_iff (P : Shape) :
    OneTile.Tiles P ↔ AbsTiles P AbsLatticeRigidMotions :=
  (motion_quarterTurns_iff P).trans (motionTiles_iff_absTiles P AbsLatticeRigidMotions)

private theorem motion_isometries_iff (P : Shape) :
    FourKey.GridTiles P ↔ MotionTiles P AbsLatticeIsometries := by
  constructor
  · rintro ⟨chosen, h⟩
    let emb : FourKey.Pose → (Cell → Cell) := fun r =>
      isoMap r.1 ⟨r.2.1 % 4, Nat.mod_lt _ (by decide)⟩ r.2.2
    refine ⟨emb '' {r | r ∈ chosen ∧ r.2.1 < 4}, ?_, fun z => ?_⟩
    · rintro _ ⟨r, _, rfl⟩
      exact mem_isometries.mpr ⟨_, _, _, rfl⟩
    · obtain ⟨r, ⟨hr, hk, x, hx, he⟩, hu⟩ := h z
      refine ⟨emb r, ⟨⟨r, ⟨hr, hk⟩, rfl⟩, x, hx, ?_⟩, ?_⟩
      · simpa [emb, isoMap, Nat.mod_eq_of_lt hk] using he
      · rintro _ ⟨⟨q, ⟨hq, hqk⟩, rfl⟩, y, hy, heq⟩
        have hq' : FourKey.cover P q z := ⟨hqk, y, hy, by
          simpa [emb, isoMap, Nat.mod_eq_of_lt hqk] using heq⟩
        exact congrArg emb (hu q ⟨hq, hq'⟩)
  · rintro ⟨T, hT, h⟩
    let toMap : FourKey.Pose → (Cell → Cell) := fun r =>
      isoMap r.1 ⟨r.2.1 % 4, Nat.mod_lt _ (by decide)⟩ r.2.2
    refine ⟨{r | r.2.1 < 4 ∧ toMap r ∈ T}, fun z => ?_⟩
    obtain ⟨f, ⟨hf, x, hx, he⟩, hu⟩ := h z
    obtain ⟨b, k, t, hfeq⟩ := mem_isometries.mp (hT hf)
    have hmem : (b, k.val, t) ∈ {r : FourKey.Pose | r.2.1 < 4 ∧ toMap r ∈ T} := by
      refine ⟨k.isLt, ?_⟩
      have : toMap (b, k.val, t) = f := by
        rw [hfeq]; simp [toMap, Nat.mod_eq_of_lt k.isLt]
      rwa [this]
    refine ⟨(b, k.val, t), ⟨hmem, k.isLt, x, hx, ?_⟩, ?_⟩
    · change isoMap b k t x = z
      rw [← congrFun hfeq x]; exact he
    · rintro ⟨c, l, u⟩ ⟨⟨hl, hlu⟩, _, y, hy, heq⟩
      have hcov : ∃ p ∈ P, toMap (c, l, u) p = z :=
        ⟨y, hy, by simpa [toMap, isoMap, Nat.mod_eq_of_lt hl] using heq⟩
      have heqf : isoMap c ⟨l % 4, Nat.mod_lt _ (by decide)⟩ u = isoMap b k t := by
        rw [← hfeq]; exact hu (toMap (c, l, u)) ⟨hlu, hcov⟩
      obtain ⟨hbc, hkl, htu⟩ := isoMap_inj heqf
      have hlval : l = k.val := by
        have := congrArg Fin.val hkl
        simpa [Nat.mod_eq_of_lt hl] using this
      exact Prod.ext hbc (Prod.ext hlval htu)

private theorem tiles_isometries_iff (P : Shape) :
    FourKey.GridTiles P ↔ AbsTiles P AbsLatticeIsometries :=
  (motion_isometries_iff P).trans (motionTiles_iff_absTiles P AbsLatticeIsometries)

/-! ### Co-r.e. membership for lattice tilings with reflections -/

private def dihedral (k : ℕ) (x : Cell) : Cell :=
  FourKey.linear (decide (4 ≤ k)) (turns (k % 4) x)

private def encodeGrid (s : Shape) : Input Cell :=
  ([0], s.flatMap fun x =>
    [((0, 0), x), ((1, 0), J x), ((2, 0), -x), ((3, 0), -J x),
     ((4, 0), FourKey.linear true x), ((5, 0), FourKey.linear true (J x)),
     ((6, 0), FourKey.linear true (-x)), ((7, 0), FourKey.linear true (-J x))])

private theorem grid_candidate (s : Shape) (c : ℕ × Cell) :
    c ∈ candidates (encodeGrid s) 0 ↔ c.1 < 8 ∧ ∃ x ∈ s, -dihedral c.1 x = c.2 := by
  rcases c with ⟨k, d⟩
  simp only [candidates, records, encodeGrid, List.mem_filterMap, List.mem_flatMap]
  constructor
  · rintro ⟨r, ⟨x, hx, hr⟩, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at h <;> rcases h with ⟨rfl, rfl⟩ <;>
      exact ⟨by decide, x, hx, by simp [dihedral, turns, FourKey.linear]⟩
  · rintro ⟨hk, x, hx, rfl⟩
    refine ⟨((k, 0), dihedral k x), ⟨x, hx, ?_⟩, by simp⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [dihedral, turns, FourKey.linear]

private def poseToIdx (r : FourKey.Pose) : ℕ × Cell :=
  ((if r.1 then 4 else 0) + r.2.1, r.2.2)

private def idxToPose (p : ℕ × Cell) : FourKey.Pose :=
  (decide (4 ≤ p.1), p.1 % 4, p.2)

private theorem idx_pose_left {r : FourKey.Pose} (hr : r.2.1 < 4) :
    idxToPose (poseToIdx r) = r := by
  rcases r with ⟨b, k, t⟩
  cases b <;> simp only [idxToPose, poseToIdx, Bool.false_eq_true, ↓reduceIte, zero_add] <;>
    ext <;> simp <;> omega

private theorem grid_tiles_iff_tileable (s : Shape) :
    FourKey.GridTiles s ↔ Tileable (encodeGrid s) := by
  classical
  let shift (z : Cell) (p : ℕ × Cell) : ℕ × Cell := (p.1, z + p.2)
  have shift_cancel (z : Cell) (p : ℕ × Cell) : shift (-z) (shift z p) = p := by simp [shift]
  have cand_iff (z : Cell) (p : ℕ × Cell) :
      p ∈ candidates (encodeGrid s) 0 ↔
        p.1 < 8 ∧ ∃ x ∈ s, (shift z p).2 + dihedral (shift z p).1 x = z := by
    rw [grid_candidate]
    simp only [shift, add_assoc, add_eq_left, neg_eq_iff_add_eq_zero, add_comm p.2]
  constructor
  · rintro ⟨chosen, h⟩
    let chosen' : Set (ℕ × Cell) := poseToIdx '' {r | r ∈ chosen ∧ r.2.1 < 4}
    refine ⟨fun k d => decide ((k, d) ∈ chosen'), ?_, ?_⟩
    · intro r hr _ _
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [encodeGrid]
    rintro q hq z
    have : q = 0 := by simpa [encodeGrid] using hq
    subst q
    obtain ⟨⟨b, k, t⟩, ⟨hr, hk, x, hx, he⟩, hu⟩ := h z
    dsimp at hk he
    simp only [decide_eq_true_eq, cand_iff z]
    refine ⟨shift (-z) (poseToIdx (b, k, t)), ?_, ?_⟩
    · refine ⟨⟨?_, x, hx, ?_⟩, ?_⟩
      · cases b <;> simp [shift, poseToIdx] <;> omega
      · have hdi : dihedral ((if b then 4 else 0) + k) x = FourKey.linear b (turns k x) := by
          cases b
          · simp [dihedral, Nat.mod_eq_of_lt hk, show ¬(4 ≤ k) by omega]
          · simp [dihedral, show (4 + k) % 4 = k by omega]
        simpa [shift, poseToIdx, hdi] using he
      · exact ⟨(b, k, t), ⟨hr, hk⟩, by simp [shift, poseToIdx]⟩
    · rintro p ⟨⟨_, y, hy, heq⟩, ⟨u, ⟨hu', huk⟩, hup⟩⟩
      change poseToIdx u = shift z p at hup
      have hpu : idxToPose (shift z p) = u := by
        rw [← hup]; exact idx_pose_left huk
      have hcov : FourKey.cover s u z := by
        refine ⟨huk, y, hy, ?_⟩
        have hdi : dihedral (shift z p).1 y = FourKey.linear u.1 (turns u.2.1 y) := by
          rw [← hpu]; rfl
        have ht : (shift z p).2 = u.2.2 := by rw [← hup]; rfl
        rw [← ht, ← hdi]; exact heq
      have hur : u = (b, k, t) := hu u ⟨hu', hcov⟩
      subst hur
      rw [← shift_cancel z p, ← hup]
  · rintro ⟨selected, _, h⟩
    let chosen : Set FourKey.Pose := idxToPose '' {p | p.1 < 8 ∧ selected p.1 p.2 = true}
    refine ⟨chosen, fun z => ?_⟩
    obtain ⟨p, ⟨hp, hsel⟩, hu⟩ := h 0 (by simp [encodeGrid]) z
    obtain ⟨hp8, x, hx, he⟩ := (cand_iff z p).mp hp
    refine ⟨idxToPose (shift z p), ⟨⟨shift z p, ⟨hp8, hsel⟩, rfl⟩,
      Nat.mod_lt _ (by decide), x, hx, he⟩, ?_⟩
    rintro r ⟨⟨q, ⟨hq8, hqsel⟩, rfl⟩, _, y, hy, heq⟩
    have he' : shift z (shift (-z) q) = q := by simp [shift]
    have hcand : shift (-z) q ∈ candidates (encodeGrid s) 0 := by
      rw [cand_iff z]
      refine ⟨hq8, y, hy, ?_⟩
      simpa [he', idxToPose, dihedral] using heq
    have hsel' : selected (shift z (shift (-z) q)).1 (shift z (shift (-z) q)).2 = true := by
      rw [he']; exact hqsel
    have eq := hu (shift (-z) q) ⟨hcand, hsel'⟩
    have : q = shift z p := by rw [← he', eq]
    rw [this]

private theorem encodeGrid_primrec : Primrec encodeGrid := by
  have neg : Primrec (fun x : Cell => -x) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) (int_negate_primrec.comp Primrec.snd)
  have j : Primrec J := Primrec.pair (int_negate_primrec.comp Primrec.snd) Primrec.fst
  have lin : Primrec (FourKey.linear true) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) Primrec.snd
  exact Primrec.pair (Primrec.const [0]) (Primrec.list_flatMap Primrec.id
    (Primrec.list_cons.comp (Primrec.pair (Primrec.const (0, 0)) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const (1, 0)) (j.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const (2, 0)) (neg.comp Primrec.snd))
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const (3, 0)) ((neg.comp j).comp Primrec.snd))
            (Primrec.list_cons.comp (Primrec.pair (Primrec.const (4, 0)) (lin.comp Primrec.snd))
              (Primrec.list_cons.comp (Primrec.pair (Primrec.const (5, 0)) ((lin.comp j).comp Primrec.snd))
                (Primrec.list_cons.comp (Primrec.pair (Primrec.const (6, 0)) ((lin.comp neg).comp Primrec.snd))
                  (Primrec.list_cons.comp (Primrec.pair (Primrec.const (7, 0))
                    ((lin.comp (neg.comp j)).comp Primrec.snd)) (Primrec.const []))))))))))

private theorem gridTiles_coRE : LeanWang.CoREPred FourKey.GridTiles := by
  have add : Primrec₂ (fun x y : Cell => x + y) := cell_add_primrec
  have neg : Primrec (fun x : Cell => -x) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) (int_negate_primrec.comp Primrec.snd)
  exact (LeanWang.REPred.comp (tileable_coRE add neg) encodeGrid_primrec.to_comp).of_eq
    (fun s => not_congr (grid_tiles_iff_tileable s).symm)

/-! ### Computability of central symmetry -/

private theorem centrallySymmetric_iff_finite (P : Shape) :
    AbsCentrallySymmetric P ↔
      match P with
      | [] => True
      | p₀ :: _ => ∃ q ∈ P, ∀ p ∈ P, p₀ + q - p ∈ P := by
  cases P with
  | nil =>
    simp [AbsCentrallySymmetric]
  | cons p₀ rest =>
    constructor
    · rintro ⟨c, hc⟩
      have hq : c - p₀ ∈ p₀ :: rest := (hc p₀).mpr (by simp)
      refine ⟨c - p₀, hq, fun p hp => ?_⟩
      have he : p₀ + (c - p₀) - p = c - p := by abel
      rw [he]
      exact (hc p).mpr hp
    · rintro ⟨q, _, hq⟩
      refine ⟨p₀ + q, fun p => ⟨fun hp => ?_, fun hp => hq p hp⟩⟩
      have h1 := hq _ hp
      have he : p₀ + q - (p₀ + q - p) = p := by abel
      rwa [he] at h1

private theorem centrallySymmetric_computable : ComputablePred AbsCentrallySymmetric := by
  have hadd : Primrec₂ (fun a b : Cell => a + b) := cell_add_primrec
  have hneg : Primrec (fun x : Cell => -x) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) (int_negate_primrec.comp Primrec.snd)
  have hsub : Primrec₂ (fun a b : Cell => a - b) :=
    (hadd.comp Primrec.fst (hneg.comp Primrec.snd)).of_eq fun _ => by
      simp [sub_eq_add_neg]
  have hmem : PrimrecPred (fun x : Cell × Shape => x.1 ∈ x.2) := by
    apply PrimrecPred.of_eq (p := fun x : Cell × Shape => ∃ a ∈ x.2, a = x.1)
    · exact Certificate.PR.ex Primrec.snd (Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    · intro x; simp
  have hinner : PrimrecPred (fun x : Cell × Cell × Shape =>
      ∀ p ∈ x.2.2, x.1 + x.2.1 - p ∈ x.2.2) := by
    apply Certificate.PR.all (Primrec.snd.comp Primrec.snd)
    exact hmem.comp (Primrec.pair
      (hsub.comp (hadd.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have houter : PrimrecPred (fun x : Cell × Shape =>
      ∃ q ∈ x.2, ∀ p ∈ x.2, x.1 + q - p ∈ x.2) := by
    apply Certificate.PR.ex Primrec.snd
    exact hinner.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
  have hhead : Primrec (fun P : Shape => P.headD (0, 0)) :=
    (Primrec.option_getD.comp Primrec.list_head? (Primrec.const (0, 0))).of_eq fun P => by
      cases P <;> rfl
  have hnil : PrimrecPred (fun P : Shape => P = []) :=
    Primrec.eq.comp Primrec.id (Primrec.const [])
  have hpr : PrimrecPred AbsCentrallySymmetric := by
    refine (hnil.or (houter.comp (Primrec.pair hhead Primrec.id))).of_eq fun P => ?_
    rw [centrallySymmetric_iff_finite]
    cases P <;> simp
  exact hpr.computablePred

private theorem coREPred_and_computable {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : LeanWang.CoREPred q) :
    LeanWang.CoREPred (fun a => p a ∧ q a) := by
  rcases hp with ⟨dec, hdec⟩
  let _ : DecidablePred p := dec
  have hpart : Partrec fun a : α =>
      cond (decide (p a)) (Part.assert (¬ q a) fun _ => Part.some ()) (Part.some ()) :=
    Partrec.cond hdec hq (Computable.const ()).partrec
  refine (Partrec.dom_re hpart).of_eq fun a => ?_
  by_cases hpa : p a <;> simp [hpa, Part.assert]

/-! ### Main lattice theorems -/

private theorem undecidable_of_coRE_hard {α : Type} [Primcodable α] {p : α → Prop}
    (h : LeanWang.CoREHard p) : ¬ ComputablePred p := by
  intro hc
  have hre : LeanWang.CoREPred fun c : Nat.Partrec.Code => ¬ (Nat.Partrec.Code.eval c 0).Dom :=
    (Partrec.dom_re (Nat.Partrec.Code.eval_part.comp Computable.id (Computable.const 0))).of_eq
      fun _ => by simp
  have hcomp := ComputablePred.computable_of_manyOneReducible (h _ hre) hc
  exact ComputablePred.halting_problem 0 (by simpa using hcomp.not)

private theorem central_reduction_lattice (motions : Set (AbsPoint → AbsPoint))
    (hm : motions = AbsLatticeRigidMotions ∨ motions = AbsLatticeIsometries) :
    ∃ f : Source.Input → Shape, Computable f ∧ ∀ i,
      AbsCentrallySymmetric (f i) ∧ (Source.Problem i ↔ AbsTiles (f i) motions) := by
  obtain ⟨f, hf, hok⟩ := Mask.symmetric_reduction
  rcases hm with rfl | rfl
  · refine ⟨f, hf, fun i => ?_⟩
    obtain ⟨hiff, _, hsym⟩ := hok i
    exact ⟨⟨(1, 1), hsym⟩, hiff.trans (tiles_quarterTurns_iff _)⟩
  · refine ⟨fun i => FourKey.replace (f i), FourKey.replace_pr.to_comp.comp hf, fun i => ?_⟩
    obtain ⟨hiff, _, hsym⟩ := hok i
    exact ⟨⟨(59, 59), FourKey.central (c := (1, 1)) hsym⟩,
      hiff.trans ((FourKey.correct _).trans (tiles_isometries_iff _))⟩

theorem tiling_coRE_complete (motions : Set (AbsPoint → AbsPoint))
    (hm : motions = AbsLatticeRigidMotions ∨ motions = AbsLatticeIsometries) :
    LeanWang.CoREComplete fun P : AbsPrototile => AbsTiles P motions := by
  refine ⟨?_, ?_⟩
  · rcases hm with rfl | rfl
    · exact tiles_coRE.of_eq fun P => not_congr (tiles_quarterTurns_iff P)
    · exact gridTiles_coRE.of_eq fun P => not_congr (tiles_isometries_iff P)
  · obtain ⟨f, hf, hok⟩ := central_reduction_lattice motions hm
    intro α _ p hp
    exact (source_hard p hp).trans ⟨f, hf, fun i => (hok i).2⟩

theorem tiling_undecidable (motions : Set (AbsPoint → AbsPoint))
    (hm : motions = AbsLatticeRigidMotions ∨ motions = AbsLatticeIsometries) :
    ¬ ComputablePred fun P : AbsPrototile => AbsTiles P motions :=
  undecidable_of_coRE_hard (tiling_coRE_complete motions hm).2

theorem central_tiling_coRE_complete (motions : Set (AbsPoint → AbsPoint))
    (hm : motions = AbsLatticeRigidMotions ∨ motions = AbsLatticeIsometries) :
    LeanWang.CoREComplete fun P : AbsPrototile =>
      AbsCentrallySymmetric P ∧ AbsTiles P motions := by
  refine ⟨coREPred_and_computable centrallySymmetric_computable
      (tiling_coRE_complete motions hm).1, ?_⟩
  obtain ⟨f, hf, hok⟩ := central_reduction_lattice motions hm
  intro α _ p hp
  exact (source_hard p hp).trans ⟨f, hf, fun i =>
    ⟨fun hi => ⟨(hok i).1, (hok i).2.mp hi⟩, fun h => (hok i).2.mpr h.2⟩⟩

theorem central_tiling_undecidable (motions : Set (AbsPoint → AbsPoint))
    (hm : motions = AbsLatticeRigidMotions ∨ motions = AbsLatticeIsometries) :
    ¬ ComputablePred fun P : AbsPrototile =>
      AbsCentrallySymmetric P ∧ AbsTiles P motions :=
  undecidable_of_coRE_hard (central_tiling_coRE_complete motions hm).2

/-! ### Aperiodic centrally symmetric tile (even with reflections) -/

private theorem period_zsmul {P : Set FourKey.Pose} {u : Cell}
    (hu : ∀ b k t, (b, k, t + u) ∈ P ↔ (b, k, t) ∈ P) (n : ℤ) (b : Bool) (k : ℕ) (t : Cell) :
    (b, k, t + (n * u.1, n * u.2)) ∈ P ↔ (b, k, t) ∈ P := by
  induction n using Int.induction_on generalizing t with
  | zero =>
    have : t + ((0 : ℤ) * u.1, (0 : ℤ) * u.2) = t := by ext <;> simp
    rw [this]
  | succ m ih =>
    have he : t + (((m : ℤ) + 1) * u.1, ((m : ℤ) + 1) * u.2) =
        (t + ((m : ℤ) * u.1, (m : ℤ) * u.2)) + u := by
      ext <;> dsimp <;> ring
    rw [he, hu, ih]
  | pred m ih =>
    have he : t + ((-(m : ℤ) - 1) * u.1, (-(m : ℤ) - 1) * u.2) + u =
        t + ((-(m : ℤ)) * u.1, (-(m : ℤ)) * u.2) := by
      ext <;> dsimp <;> ring
    rw [← hu, he, ih]

private theorem recover_independent {s : Shape} {T : Set (AbsPoint → AbsPoint)}
    (hTsub : T ⊆ AbsLatticeIsometries) (hT : MotionIsTiling (FourKey.replace s) T)
    (h : MotionFullyPeriodic T) :
    Periodic.Independent s := by
  obtain ⟨u, v, huT, hvT, hli⟩ := h
  have hdet : u.1 * v.2 - u.2 * v.1 ≠ 0 := by
    intro h0
    have hcoeff (a b : ℤ) (hab : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
      have hsum : ∑ i : Fin 2, ![a, b] i • ![u, v] i = 0 := by
        simpa [Fin.sum_univ_two] using hab
      have hzero := Fintype.linearIndependent_iff.mp hli ![a, b] hsum
      exact ⟨hzero 0, hzero 1⟩
    by_cases hu1 : u.1 = 0
    · by_cases hu2 : u.2 = 0
      · exact one_ne_zero (hcoeff 1 0 (by ext <;> simp [hu1, hu2])).1
      · simp [hu1] at h0
        rcases h0 with h0 | hv1
        · exact hu2 h0
        · have h1 := (hcoeff v.2 (-u.2) (by
            ext
            · simp [zsmul_eq_mul, hu1, hv1]
            · simp [zsmul_eq_mul]; ring)).2
          omega
    · have h1 := (hcoeff v.1 (-u.1) (by
        ext
        · simp [zsmul_eq_mul]; ring
        · simp [zsmul_eq_mul]; linear_combination -h0)).2
      omega
  let toMap : FourKey.Pose → (Cell → Cell) := fun r =>
    isoMap r.1 ⟨r.2.1 % 4, Nat.mod_lt _ (by decide)⟩ r.2.2
  let P₀ : Set FourKey.Pose := {r | r.2.1 < 4 ∧ toMap r ∈ T}
  have hExact₀ : FourKey.Exact (FourKey.replace s) P₀ := by
    intro z
    obtain ⟨f, ⟨hf, x, hx, he⟩, hu⟩ := hT z
    obtain ⟨b, k, t, hfeq⟩ := mem_isometries.mp (hTsub hf)
    have hmem : (b, k.val, t) ∈ P₀ := by
      refine ⟨k.isLt, ?_⟩
      have : toMap (b, k.val, t) = f := by
        rw [hfeq]; simp [toMap, Nat.mod_eq_of_lt k.isLt]
      rwa [this]
    refine ⟨(b, k.val, t), ⟨hmem, k.isLt, x, hx, ?_⟩, ?_⟩
    · change isoMap b k t x = z
      rw [← congrFun hfeq x]; exact he
    · rintro ⟨c, l, u'⟩ ⟨⟨hl, hlu⟩, _, y, hy, heq⟩
      have hcov : ∃ p ∈ FourKey.replace s, toMap (c, l, u') p = z :=
        ⟨y, hy, by simpa [toMap, isoMap, Nat.mod_eq_of_lt hl] using heq⟩
      have heqf : isoMap c ⟨l % 4, Nat.mod_lt _ (by decide)⟩ u' = isoMap b k t := by
        rw [← hfeq]; exact hu (toMap (c, l, u')) ⟨hlu, hcov⟩
      obtain ⟨hbc, hkl, htu⟩ := isoMap_inj heqf
      have hlval : l = k.val := by
        have := congrArg Fin.val hkl
        simpa [Nat.mod_eq_of_lt hl] using this
      exact Prod.ext hbc (Prod.ext hlval htu)
  have hP₀_per (w : Cell) (hw : ∀ f, (fun p => f p + w) ∈ T ↔ f ∈ T) :
      ∀ b k t, (b, k, t + w) ∈ P₀ ↔ (b, k, t) ∈ P₀ := by
    intro b k t
    have hshift : toMap (b, k, t + w) = fun p => toMap (b, k, t) p + w := by
      funext p; simp [toMap, isoMap]; abel
    simp only [P₀, Set.mem_ofPred_eq, hshift, hw]
  have hu₀ := hP₀_per u huT
  have hv₀ := hP₀_per v hvT
  obtain ⟨⟨b₀, k₀, t₀⟩, ⟨hp₀, hc₀⟩, _⟩ := hExact₀ 0
  have norm : ∃ (P₁ : Set FourKey.Pose) (u₁ v₁ : Cell) (k₁ : ℕ) (t₁ : Cell),
      FourKey.Exact (FourKey.replace s) P₁ ∧
      (false, k₁, t₁) ∈ P₁ ∧ FourKey.cover (FourKey.replace s) (false, k₁, t₁) 0 ∧
      (∀ b k t, (b, k, t + u₁) ∈ P₁ ↔ (b, k, t) ∈ P₁) ∧
      (∀ b k t, (b, k, t + v₁) ∈ P₁ ↔ (b, k, t) ∈ P₁) ∧
      u₁.1 * v₁.2 - u₁.2 * v₁.1 ≠ 0 := by
    cases b₀ with
    | false => exact ⟨P₀, u, v, k₀, t₀, hExact₀, hp₀, hc₀, hu₀, hv₀, hdet⟩
    | true =>
      let P₁ := FourKey.reflect '' P₀
      have hExact₁ : FourKey.Exact (FourKey.replace s) P₁ := by
        intro z
        let x := FourKey.linear true z
        have ex : FourKey.linear true x = z := by simp [x, FourKey.linear]
        rw [← ex]
        obtain ⟨r, ⟨hr, e⟩, hu⟩ := hExact₀ x
        refine ⟨_, ⟨⟨_, hr, rfl⟩, (FourKey.mirrored _ _ _).mpr e⟩, ?_⟩
        rintro _ ⟨⟨w, hw, rfl⟩, e'⟩
        exact congrArg FourKey.reflect (hu w ⟨hw, (FourKey.mirrored _ _ _).mp e'⟩)
      have hper₁ (w : Cell) (hw : ∀ b k t, (b, k, t + w) ∈ P₀ ↔ (b, k, t) ∈ P₀) :
          ∀ b k t, (b, k, t + FourKey.linear true w) ∈ P₁ ↔ (b, k, t) ∈ P₁ := by
        intro b k t
        have lin_add (a c : Cell) : FourKey.linear true (a + c) =
            FourKey.linear true a + FourKey.linear true c := by
          simp [FourKey.linear, Prod.ext_iff]; omega
        have lin_inv (a : Cell) : FourKey.linear true (FourKey.linear true a) = a := by
          simp [FourKey.linear]
        have mem_iff (b' k' t') : (b', k', t') ∈ P₁ ↔ (!b', k', FourKey.linear true t') ∈ P₀ := by
          constructor
          · rintro ⟨⟨c, l, r⟩, hcr, heq⟩
            simp [FourKey.reflect, Prod.ext_iff] at heq
            rcases heq with ⟨rfl, rfl, hrt⟩
            have hr : FourKey.linear true t' = r := by
              rw [← lin_inv r]
              exact congrArg (FourKey.linear true) (Prod.ext hrt.1.symm hrt.2.symm)
            rw [hr]; exact hcr
          · intro hmem
            refine ⟨(!b', k', FourKey.linear true t'), hmem, ?_⟩
            simp [FourKey.reflect, lin_inv]
        rw [mem_iff, mem_iff, lin_add, lin_inv]
        exact hw (!b) k (FourKey.linear true t)
      have hc₁ : FourKey.cover (FourKey.replace s) (false, k₀, FourKey.linear true t₀) 0 := by
        have e := (FourKey.mirrored _ _ _).mpr hc₀
        rw [show FourKey.linear true 0 = 0 by simp [FourKey.linear, Prod.ext_iff]] at e
        exact e
      have hdet₁ : (FourKey.linear true u).1 * (FourKey.linear true v).2 -
          (FourKey.linear true u).2 * (FourKey.linear true v).1 ≠ 0 := by
        simp [FourKey.linear]; intro h; apply hdet; linarith
      exact ⟨P₁, FourKey.linear true u, FourKey.linear true v, k₀, FourKey.linear true t₀,
        hExact₁, ⟨_, hp₀, rfl⟩, hc₁, hper₁ u hu₀, hper₁ v hv₀, hdet₁⟩
  obtain ⟨P₁, u₁, v₁, k₁, t₁, hExact₁, hp₁, hc₁, hu₁, hv₁, hdet₁⟩ := norm
  obtain ⟨hk₁, x₁, hx₁, _⟩ := (FourKey.cover_iff _ _ _).mp hc₁
  let a := (FourKey.anchor (false, k₁, t₁) x₁).2
  have ha : (false, a) ∈ FourKey.pieces s P₁ := ⟨_, hp₁, hk₁, x₁, hx₁, rfl⟩
  let Q : Set Periodic.Placement := FourKey.embed a ⁻¹' P₁
  refine ⟨Q, u₁, v₁, ?_, ?_, ?_, hdet₁⟩
  · intro w
    obtain ⟨⟨b, l, u'⟩, hu', hl, y, hy, he⟩ := FourKey.grid (FourKey.layout hExact₁) ha w
    have hb : b = false := (Prod.mk.inj he).1
    subst b
    let p : Periodic.Placement := (l, w - turns l y)
    have ep : FourKey.embed a p = (false, l, u') := by
      simp [FourKey.embed, p, FourKey.anchor, FourKey.linear, FourKey.mirror,
        FourKey.scale, Prod.ext_iff] at he ⊢
      omega
    have hp' : p ∈ Q := by
      show FourKey.embed a p ∈ P₁
      rw [ep]; exact hu'
    have hc' : Covers s p w := ⟨hl, y, hy, sub_add_cancel _ _⟩
    refine ⟨p, ⟨hp', hc'⟩, ?_⟩
    rintro q ⟨hq, hq'⟩
    exact FourKey.embed_inj a ((hExact₁ _).unique ⟨hq, FourKey.common a hq'⟩ ⟨hp', FourKey.common a hc'⟩)
  · intro k x
    change FourKey.embed a (k, x + u₁) ∈ P₁ ↔ FourKey.embed a (k, x) ∈ P₁
    have he : FourKey.embed a (k, x + u₁) =
        (false, k, (a + FourKey.scale x + FourKey.adjust k) + (30 * u₁.1, 30 * u₁.2)) := by
      simp [FourKey.embed, FourKey.scale, Prod.ext_iff]; omega
    rw [he]
    exact period_zsmul hu₁ 30 false k (a + FourKey.scale x + FourKey.adjust k)
  · intro k x
    change FourKey.embed a (k, x + v₁) ∈ P₁ ↔ FourKey.embed a (k, x) ∈ P₁
    have he : FourKey.embed a (k, x + v₁) =
        (false, k, (a + FourKey.scale x + FourKey.adjust k) + (30 * v₁.1, 30 * v₁.2)) := by
      simp [FourKey.embed, FourKey.scale, Prod.ext_iff]; omega
    rw [he]
    exact period_zsmul hv₁ 30 false k (a + FourKey.scale x + FourKey.adjust k)

private def shiftSet (w : AbsPoint) (A : Set AbsPoint) : Set AbsPoint :=
  {p + w | p ∈ A}

private theorem shiftSet_zero (A : Set AbsPoint) : shiftSet 0 A = A := by
  ext x; simp [shiftSet]

private theorem shiftSet_add (w₁ w₂ : AbsPoint) (A : Set AbsPoint) :
    shiftSet w₂ (shiftSet w₁ A) = shiftSet (w₁ + w₂) A := by
  ext x
  constructor
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, (add_assoc p w₁ w₂).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p + w₁, ⟨p, hp, rfl⟩, add_assoc p w₁ w₂⟩

private theorem shiftSet_eq_self_imp_zero {A : Set AbsPoint} (hfin : A.Finite)
    (hne : A.Nonempty) {w : AbsPoint} (hw : shiftSet w A = A) : w = 0 := by
  by_contra hne0
  obtain ⟨x, hx⟩ := hne
  have hmem : ∀ n : ℕ, x + (n : ℤ) • w ∈ A := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have : (x + (n : ℤ) • w) + w ∈ shiftSet w A := ⟨x + (n : ℤ) • w, ih, rfl⟩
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
  have hinf : (Set.range (fun n : ℕ => x + (n : ℤ) • w)).Infinite :=
    Set.infinite_range_of_injective hinj
  exact hinf (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hmem n))

private theorem isPeriod_zsmul {T : Set (Set AbsPoint)} {u : AbsPoint}
    (hu : AbsIsPeriod T u) (n : ℤ) (A : Set AbsPoint) :
    shiftSet (n • u) A ∈ T ↔ A ∈ T := by
  induction n using Int.induction_on generalizing A with
  | zero => simp [shiftSet_zero]
  | succ m ih =>
    have hstep : shiftSet (((m : ℤ) + 1) • u) A = shiftSet u (shiftSet ((m : ℤ) • u) A) := by
      rw [shiftSet_add, add_smul, one_smul]
    rw [hstep]
    exact (hu (shiftSet ((m : ℤ) • u) A)).symm.trans (ih A)
  | pred m ih =>
    have hstep : shiftSet u (shiftSet ((-(m : ℤ) - 1) • u) A) = shiftSet (-(m : ℤ) • u) A := by
      rw [shiftSet_add]
      congr 1
      ext <;> simp [zsmul_eq_mul] <;> ring
    have h1 := (hu (shiftSet ((-(m : ℤ) - 1) • u) A)).symm
    change shiftSet u (shiftSet ((-(m : ℤ) - 1) • u) A) ∈ T ↔ _ at h1
    rw [← h1, hstep]
    exact ih A

private theorem isometry_shift_mem {f : AbsPoint → AbsPoint} (hf : f ∈ AbsLatticeIsometries)
    (w : AbsPoint) : (· + w) ∘ f ∈ AbsLatticeIsometries := by
  obtain ⟨b, k, t, rfl⟩ := mem_isometries.mp hf
  refine mem_isometries.mpr ⟨b, k, t + w, funext fun p => ?_⟩
  simp [isoMap]; abel

private theorem orbit_normalize_periodic {P : AbsPrototile} {T : Set (Set AbsPoint)}
    (hTsub : T ⊆ AbsPlacements P AbsLatticeIsometries) (hT : AbsIsTiling T)
    (hper : AbsFullyPeriodic T) :
    ∃ T' ⊆ AbsLatticeIsometries, MotionIsTiling P T' ∧ MotionFullyPeriodic T' := by
  obtain ⟨u, v, hli, hu, hv⟩ := hper
  have hPne : P ≠ [] := by
    intro hnil
    obtain ⟨A, ⟨hA, h0A⟩, _⟩ := hT (0, 0)
    obtain ⟨f, _, rfl⟩ := hTsub hA
    obtain ⟨p, hp, _⟩ := h0A
    simp [hnil] at hp
  have hAfin (A : T) : A.1.Finite := by
    obtain ⟨f, _, hf⟩ := hTsub A.2
    rw [← hf]
    exact (List.finite_toSet P).image f
  have hAne (A : T) : A.1.Nonempty := by
    obtain ⟨f, _, hf⟩ := hTsub A.2
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil P hPne
    rw [← hf]
    exact ⟨f p, p, hp, rfl⟩
  have hlin_zero {a b : ℤ} (hab : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
    have hsum : ∑ i : Fin 2, ![a, b] i • ![u, v] i = 0 := by
      simpa [Fin.sum_univ_two] using hab
    have hzero := Fintype.linearIndependent_iff.mp hli ![a, b] hsum
    exact ⟨hzero 0, hzero 1⟩
  have huniq_ab {A : T} {a₁ b₁ a₂ b₂ : ℤ}
      (heq : shiftSet (a₁ • u + b₁ • v) A.1 = shiftSet (a₂ • u + b₂ • v) A.1) :
      a₁ = a₂ ∧ b₁ = b₂ := by
    have h1 := congrArg (shiftSet (-(a₂ • u + b₂ • v))) heq
    rw [shiftSet_add, shiftSet_add, add_neg_cancel, shiftSet_zero] at h1
    have hdiff : (a₁ • u + b₁ • v) + -(a₂ • u + b₂ • v) = (a₁ - a₂) • u + (b₁ - b₂) • v := by
      ext <;> simp [zsmul_eq_mul] <;> ring
    rw [hdiff] at h1
    have h0 := shiftSet_eq_self_imp_zero (hAfin A) (hAne A) h1
    have ⟨ha, hb⟩ := hlin_zero h0
    omega
  let rel : T → T → Prop := fun A B => ∃ a b : ℤ, B.1 = shiftSet (a • u + b • v) A.1
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun A => ⟨0, 0, by simp [shiftSet_zero]⟩, ?_, ?_⟩
    · rintro A B ⟨a, b, hAB⟩
      refine ⟨-a, -b, ?_⟩
      rw [hAB, shiftSet_add]
      have h0 : (a • u + b • v) + ((-a) • u + (-b) • v) = 0 := by
        ext <;> simp [zsmul_eq_mul] <;> ring
      rw [h0, shiftSet_zero]
    · rintro A B C ⟨a₁, b₁, hAB⟩ ⟨a₂, b₂, hBC⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [hBC, hAB, shiftSet_add]
      congr 1
      ext <;> simp [zsmul_eq_mul] <;> ring
  let orbSetoid : Setoid T := ⟨rel, hrel_equiv⟩
  let rep : T → T := fun A => Quotient.out (Quotient.mk orbSetoid A)
  have hrep_rel (A : T) : rel (rep A) A := Quotient.exact (Quotient.out_eq (Quotient.mk orbSetoid A))
  have hrep_eq {A B : T} (hAB : rel A B) : rep A = rep B :=
    congrArg Quotient.out (Quotient.sound hAB)
  let baseMotion : T → (AbsPoint → AbsPoint) := fun B => Classical.choose (hTsub B.2)
  have hbase_mem (B : T) : baseMotion B ∈ AbsLatticeIsometries :=
    (Classical.choose_spec (hTsub B.2)).1
  have hbase_img (B : T) : {baseMotion B p | p ∈ P} = B.1 :=
    (Classical.choose_spec (hTsub B.2)).2
  let aOf : T → ℤ := fun A => Classical.choose (hrep_rel A)
  let bOf : T → ℤ := fun A => Classical.choose (Classical.choose_spec (hrep_rel A))
  have hab_spec (A : T) : A.1 = shiftSet (aOf A • u + bOf A • v) (rep A).1 :=
    Classical.choose_spec (Classical.choose_spec (hrep_rel A))
  let chosen : T → (AbsPoint → AbsPoint) :=
    fun A => (· + (aOf A • u + bOf A • v)) ∘ baseMotion (rep A)
  have hchosen_mem (A : T) : chosen A ∈ AbsLatticeIsometries :=
    isometry_shift_mem (hbase_mem (rep A)) _
  have hchosen_img (A : T) : {chosen A p | p ∈ P} = A.1 := by
    rw [hab_spec A, ← hbase_img (rep A)]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨baseMotion (rep A) p, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hchosen_shift_u (A : T) (s' : ℤ) :
      chosen ⟨shiftSet (s' • u) A.1, (isPeriod_zsmul hu s' A.1).mpr A.2⟩ =
        (· + (s' • u)) ∘ chosen A := by
    let B : T := ⟨shiftSet (s' • u) A.1, (isPeriod_zsmul hu s' A.1).mpr A.2⟩
    have hrelAB : rel A B := ⟨s', 0, by simp [B]⟩
    have hrepB : rep B = rep A := (hrep_eq hrelAB).symm
    have hB1 : shiftSet (aOf B • u + bOf B • v) (rep A).1 =
        shiftSet ((aOf A + s') • u + bOf A • v) (rep A).1 := by
      have h1 := hab_spec B
      rw [hrepB] at h1
      rw [← h1]
      change shiftSet (s' • u) A.1 = _
      rw [hab_spec A, shiftSet_add]
      congr 1
      ext <;> simp [zsmul_eq_mul] <;> ring
    obtain ⟨ha, hb⟩ := huniq_ab hB1
    change chosen B = (· + (s' • u)) ∘ chosen A
    funext p
    simp only [chosen, hrepB, ha, hb, Function.comp_apply]
    ext <;> simp [zsmul_eq_mul] <;> ring
  have hchosen_shift_v (A : T) (s' : ℤ) :
      chosen ⟨shiftSet (s' • v) A.1, (isPeriod_zsmul hv s' A.1).mpr A.2⟩ =
        (· + (s' • v)) ∘ chosen A := by
    let B : T := ⟨shiftSet (s' • v) A.1, (isPeriod_zsmul hv s' A.1).mpr A.2⟩
    have hrelAB : rel A B := ⟨0, s', by simp [B]⟩
    have hrepB : rep B = rep A := (hrep_eq hrelAB).symm
    have hB1 : shiftSet (aOf B • u + bOf B • v) (rep A).1 =
        shiftSet (aOf A • u + (bOf A + s') • v) (rep A).1 := by
      have h1 := hab_spec B
      rw [hrepB] at h1
      rw [← h1]
      change shiftSet (s' • v) A.1 = _
      rw [hab_spec A, shiftSet_add]
      congr 1
      ext <;> simp [zsmul_eq_mul] <;> ring
    obtain ⟨ha, hb⟩ := huniq_ab hB1
    change chosen B = (· + (s' • v)) ∘ chosen A
    funext p
    simp only [chosen, hrepB, ha, hb, Function.comp_apply]
    ext <;> simp [zsmul_eq_mul] <;> ring
  refine ⟨Set.range chosen, ?_, fun z => ?_, u, v, ?_, ?_, hli⟩
  · rintro _ ⟨A, rfl⟩
    exact hchosen_mem A
  · obtain ⟨A, ⟨hA, hzA⟩, huniq⟩ := hT z
    refine ⟨chosen ⟨A, hA⟩, ⟨⟨⟨A, hA⟩, rfl⟩, ?_⟩, ?_⟩
    · have : z ∈ {chosen ⟨A, hA⟩ p | p ∈ P} := by rw [hchosen_img]; exact hzA
      exact this
    · rintro _ ⟨⟨B, rfl⟩, p, hp, hbp⟩
      have hzB : z ∈ B.1 := by rw [← hchosen_img B]; exact ⟨p, hp, hbp⟩
      have hBA : B.1 = A := huniq B.1 ⟨B.2, hzB⟩
      exact congrArg chosen (Subtype.ext hBA)
  · intro f
    constructor
    · rintro ⟨B, hB⟩
      let B' : T := ⟨shiftSet ((-1 : ℤ) • u) B.1, (isPeriod_zsmul hu (-1) B.1).mpr B.2⟩
      refine ⟨B', ?_⟩
      have h1 := hchosen_shift_u B (-1)
      funext p
      have h2 := congrFun h1 p
      have h3 := congrFun hB p
      simp only [Function.comp_apply] at h2 h3
      have h4 : chosen B' p = chosen B p + (-1 : ℤ) • u := h2
      rw [h4, h3]
      ext <;> simp
    · rintro ⟨A, rfl⟩
      refine ⟨⟨shiftSet ((1 : ℤ) • u) A.1, (isPeriod_zsmul hu 1 A.1).mpr A.2⟩, ?_⟩
      simpa using hchosen_shift_u A 1
  · intro f
    constructor
    · rintro ⟨B, hB⟩
      let B' : T := ⟨shiftSet ((-1 : ℤ) • v) B.1, (isPeriod_zsmul hv (-1) B.1).mpr B.2⟩
      refine ⟨B', ?_⟩
      have h1 := hchosen_shift_v B (-1)
      funext p
      have h2 := congrFun h1 p
      have h3 := congrFun hB p
      simp only [Function.comp_apply] at h2 h3
      have h4 : chosen B' p = chosen B p + (-1 : ℤ) • v := h2
      rw [h4, h3]
      ext <;> simp
    · rintro ⟨A, rfl⟩
      refine ⟨⟨shiftSet ((1 : ℤ) • v) A.1, (isPeriod_zsmul hv 1 A.1).mpr A.2⟩, ?_⟩
      simpa using hchosen_shift_v A 1

theorem aperiodic_tile :
    ∃ P : AbsPrototile, AbsCentrallySymmetric P ∧ AbsTiles P AbsLatticeRigidMotions ∧
      ∀ T ⊆ AbsPlacements P AbsLatticeIsometries, AbsIsTiling T → ¬ AbsFullyPeriodic T := by
  obtain ⟨s, ⟨_, hsym⟩, htiles, hno⟩ := central_no_double_period
  refine ⟨FourKey.replace s, ⟨(59, 59), FourKey.central (c := (1, 1)) hsym⟩,
    (tiles_quarterTurns_iff _).mp ((FourKey.proper s).mp htiles),
    fun _ hsub htil hd => ?_⟩
  obtain ⟨T', hT'sub, hT'til, hT'per⟩ := orbit_normalize_periodic hsub htil hd
  exact hno (recover_independent hT'sub hT'til hT'per)

/-! ### Tiling `ℝ²` by Euclidean motions -/

noncomputable section

private def half : AbsRealPoint := WithLp.toLp 2 ![((1 : ℝ) / 2), (1 / 2)]

private def toPlane (x : AbsRealPoint) : FourKey.Plane := (x 0, x 1)
private def ofPlane (z : FourKey.Plane) : AbsRealPoint := WithLp.toLp 2 ![z.1, z.2]

private theorem toPlane_ofPlane (z : FourKey.Plane) : toPlane (ofPlane z) = z := by
  rcases z with ⟨a, b⟩
  rfl

private theorem ofPlane_toPlane (x : AbsRealPoint) : ofPlane (toPlane x) = x := by
  ext i
  fin_cases i <;> rfl

private def conjFrame (f : AbsMotion) : FourKey.Frame where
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

private theorem conjFrame_apply (f : AbsMotion) (z : FourKey.Plane) :
    conjFrame f z = toPlane (f (ofPlane z + half) - half) := rfl

private theorem conjFrame_inj : Function.Injective conjFrame := by
  intro f g h
  apply AffineIsometryEquiv.ext
  intro x
  have h1 := congrArg (fun k : FourKey.Frame => k (toPlane (x - half))) h
  rw [conjFrame_apply, conjFrame_apply, ofPlane_toPlane, sub_add_cancel] at h1
  have h2 := congrArg ofPlane h1
  rw [ofPlane_toPlane, ofPlane_toPlane] at h2
  exact sub_left_inj.mp h2

private theorem conjFrame_rigid (f : AbsMotion) : FourKey.Rigid (conjFrame f) := by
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

private theorem solid_iff (P : Shape) (x : AbsRealPoint) :
    x ∈ AbsSolid P ↔ toPlane (x - half) ∈ FourKey.solid P := by
  constructor
  · rintro ⟨p, hp, h0l, h0u, h1l, h1u⟩
    refine ⟨p, hp, ?_, ?_⟩
    · change |(x 0 - (1 : ℝ) / 2) - (p.1 : ℝ)| ≤ 1 / 2
      rw [abs_le]; constructor <;> linarith
    · change |(x 1 - (1 : ℝ) / 2) - (p.2 : ℝ)| ≤ 1 / 2
      rw [abs_le]; constructor <;> linarith
  · rintro ⟨p, hp, h0, h1⟩
    change |(x 0 - (1 : ℝ) / 2) - (p.1 : ℝ)| ≤ 1 / 2 at h0
    change |(x 1 - (1 : ℝ) / 2) - (p.2 : ℝ)| ≤ 1 / 2 at h1
    rw [abs_le] at h0 h1
    exact ⟨p, hp, by linarith, by linarith, by linarith, by linarith⟩

private theorem conjFrame_image (f : AbsMotion) (P : Shape) (x : AbsRealPoint) :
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

private theorem realTiles_iff_planeTiles (P : Shape) (motions : Set AbsMotion) :
    AbsRealTiles P motions ↔ FourKey.PlaneTiles (conjFrame '' motions) P := by
  let φ : AbsRealPoint → FourKey.Plane := fun x => toPlane (x - half)
  let ψ : FourKey.Plane → AbsRealPoint := fun z => ofPlane z + half
  have hφ_mp : MeasureTheory.MeasurePreserving φ MeasureTheory.volume MeasureTheory.volume := by
    have h1 := MeasureTheory.measurePreserving_sub_right
      (MeasureTheory.volume : MeasureTheory.Measure AbsRealPoint) half
    have h2 := PiLp.volume_preserving_ofLp (Fin 2)
    have h3 := MeasureTheory.volume_preserving_finTwoArrow ℝ
    exact h3.comp (h2.comp h1)
  have hψ_mp : MeasureTheory.MeasurePreserving ψ MeasureTheory.volume MeasureTheory.volume := by
    have h1 := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
    have h2 := PiLp.volume_preserving_toLp (Fin 2)
    have h3 := MeasureTheory.measurePreserving_add_right
      (MeasureTheory.volume : MeasureTheory.Measure AbsRealPoint) half
    have he : ψ = (fun x : AbsRealPoint => x + half) ∘
        (WithLp.toLp 2) ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
      funext z; rcases z with ⟨a, b⟩; ext i; fin_cases i <;> rfl
    rw [he]
    exact h3.comp (h2.comp h1)
  constructor
  · rintro ⟨T, hT, hae⟩
    refine ⟨conjFrame '' T, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨conjFrame_rigid f, ⟨f, hT hf, rfl⟩⟩
    · filter_upwards [hψ_mp.quasiMeasurePreserving.ae hae] with z hz
      obtain ⟨f, ⟨hf, hfx⟩, hu⟩ := hz
      have hφψ : φ (ψ z) = z := by simp [φ, ψ, toPlane_ofPlane]
      refine ⟨conjFrame f, ⟨⟨f, hf, rfl⟩, ?_⟩, ?_⟩
      · rw [← hφψ]; exact (conjFrame_image f P (ψ z)).mp hfx
      · rintro _ ⟨⟨g, hg, rfl⟩, hgx⟩
        rw [← hφψ] at hgx
        exact congrArg conjFrame (hu g ⟨hg, (conjFrame_image g P (ψ z)).mpr hgx⟩)
  · rintro ⟨F, hF, hae⟩
    let T : Set AbsMotion := conjFrame ⁻¹' F ∩ motions
    refine ⟨T, Set.inter_subset_right, ?_⟩
    filter_upwards [hφ_mp.quasiMeasurePreserving.ae hae] with x hx
    obtain ⟨g, ⟨hg, hgx⟩, hu⟩ := hx
    obtain ⟨_, f, hfm, rfl⟩ := hF g hg
    refine ⟨f, ⟨⟨hg, hfm⟩, (conjFrame_image f P x).mpr hgx⟩, ?_⟩
    rintro f' ⟨⟨hf'F, _⟩, hfx'⟩
    exact conjFrame_inj (hu (conjFrame f') ⟨hf'F, (conjFrame_image f' P x).mp hfx'⟩)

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
  refine ⟨rotMap k t, mem_quarterTurns.mpr ⟨_, _, rfl⟩, fun p => ?_⟩
  rw [latticeMotion_apply]
  ext i
  fin_cases k <;> fin_cases i <;> simp [AbsEmbed, ofPlane, quarterLinear, rotMap, turns, J]

private theorem admitsGrid_of_subset {motions : Set AbsMotion}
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

theorem central_real_tiling_coRE_hard (motions : Set AbsMotion)
    (hm : AbsRealLatticeRigidMotions ⊆ motions) :
    LeanWang.CoREHard fun P : AbsPrototile =>
      AbsCentrallySymmetric P ∧ AbsRealTiles P motions := by
  obtain ⟨f, hf, hok⟩ := Mask.symmetric_reduction
  intro α _ p hp
  refine (source_hard p hp).trans
    ⟨fun i => FourKey.replace (f i), FourKey.replace_pr.to_comp.comp hf, fun i => ?_⟩
  have hsym : AbsCentrallySymmetric (FourKey.replace (f i)) :=
    ⟨(59, 59), FourKey.central (c := (1, 1)) (hok i).2.2⟩
  have hiff : Source.Problem i ↔ AbsRealTiles (FourKey.replace (f i)) motions :=
    (hok i).1.trans ((FourKey.euclidean (admitsGrid_of_subset hm) (f i)).trans
      (realTiles_iff_planeTiles _ motions).symm)
  exact ⟨fun hi => ⟨hsym, hiff.mp hi⟩, fun h => hiff.mpr h.2⟩

theorem central_real_tiling_undecidable (motions : Set AbsMotion)
    (hm : AbsRealLatticeRigidMotions ⊆ motions) :
    ¬ ComputablePred fun P : AbsPrototile =>
      AbsCentrallySymmetric P ∧ AbsRealTiles P motions :=
  undecidable_of_coRE_hard (central_real_tiling_coRE_hard motions hm)

end

end OneTile.AbstractBridge
