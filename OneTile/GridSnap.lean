import OneTile.Euclidean
import OneTile.KeyGrid
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Connected.Basic

/-! Grid-snapping and co-RE membership for Euclidean tilings of `ℝ²` by any
translation-invariant set of motions (`@lem:grid-snap` in `slop.texlish`). -/
namespace OneTile.FourKey
open MeasureTheory Set LeanTrominoes.Computability LeanTrominoes.PeriodicSubspaceTiling

/-! ### Part 1: Lattice tilings with any orientation subset `H ⊆ D₄` are co-RE -/

def dihedral (k : ℕ) (x : Cell) : Cell :=
  linear (decide (4 ≤ k)) (turns (k % 4) x)

def TilesWith (H : Finset (Fin 8)) (s : Shape) : Prop :=
  ∃ chosen : Set (Fin 8 × Cell), (∀ p ∈ chosen, p.1 ∈ H) ∧
    ∀ z : Cell, ∃! p, p ∈ chosen ∧ ∃ x ∈ s, p.2 + dihedral p.1.val x = z

private def dihedralOp (k : Fin 8) (x : Cell) : Cell :=
  match k with
  | 0 => x
  | 1 => J x
  | 2 => -x
  | 3 => -J x
  | 4 => linear true x
  | 5 => linear true (J x)
  | 6 => linear true (-x)
  | 7 => linear true (-J x)

private theorem dihedralOp_eq (k : Fin 8) (x : Cell) :
    dihedralOp k x = dihedral k.val x := by
  fin_cases k <;> simp [dihedralOp, dihedral, turns, linear]

private def encodeWithList (hs : List (Fin 8)) (s : Shape) : Input Cell :=
  ([0], s.flatMap fun x => hs.map fun k => ((k.val, 0), dihedralOp k x))

private theorem dihedralOp_primrec (k : Fin 8) : Primrec (dihedralOp k) := by
  have neg : Primrec (fun x : Cell => -x) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) (int_negate_primrec.comp Primrec.snd)
  have j : Primrec J := Primrec.pair (int_negate_primrec.comp Primrec.snd) Primrec.fst
  have lin : Primrec (linear true) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) Primrec.snd
  fin_cases k
  · exact Primrec.id
  · exact j
  · exact neg
  · exact neg.comp j
  · exact lin
  · exact lin.comp j
  · exact lin.comp neg
  · exact lin.comp (neg.comp j)

private theorem mapDihedral_primrec : ∀ l : List (Fin 8),
    Primrec (fun x : Cell => l.map fun k => ((k.val, 0), dihedralOp k x))
  | [] => Primrec.const []
  | k :: rest =>
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const (k.val, 0)) (dihedralOp_primrec k))
      (mapDihedral_primrec rest)

private theorem encodeWithList_primrec (hs : List (Fin 8)) : Primrec (encodeWithList hs) :=
  Primrec.pair (Primrec.const [0])
    (Primrec.list_flatMap Primrec.id ((mapDihedral_primrec hs).comp Primrec.snd))

private theorem candidate_encodeWithList (hs : List (Fin 8)) (s : Shape) (c : ℕ × Cell) :
    c ∈ candidates (encodeWithList hs s) 0 ↔
      ∃ k ∈ hs, k.val = c.1 ∧ ∃ x ∈ s, -dihedral k.val x = c.2 := by
  rcases c with ⟨n, d⟩
  simp only [candidates, records, encodeWithList, List.mem_filterMap, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro ⟨r, ⟨x, hx, k, hk, rfl⟩, h⟩
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨k, hk, rfl, x, hx, by rw [dihedralOp_eq]⟩
  · rintro ⟨k, hk, rfl, x, hx, rfl⟩
    refine ⟨((k.val, 0), dihedralOp k x), ⟨x, hx, k, hk, rfl⟩, ?_⟩
    simp [dihedralOp_eq]

private theorem tilesWith_iff_tileable (H : Finset (Fin 8)) (s : Shape) :
    TilesWith H s ↔ Tileable (encodeWithList H.toList s) := by
  classical
  let shift (z : Cell) (p : ℕ × Cell) : ℕ × Cell := (p.1, z + p.2)
  have shift_cancel (z : Cell) (p : ℕ × Cell) : shift (-z) (shift z p) = p := by simp [shift]
  have cand_iff (z : Cell) (p : ℕ × Cell) :
      p ∈ candidates (encodeWithList H.toList s) 0 ↔
        ∃ k ∈ H, k.val = (shift z p).1 ∧ ∃ x ∈ s, (shift z p).2 + dihedral k.val x = z := by
    rw [candidate_encodeWithList]
    simp only [Finset.mem_toList, shift, add_assoc, add_eq_left, neg_eq_iff_add_eq_zero,
      add_comm p.2]
  constructor
  · rintro ⟨chosen, hH, hcov⟩
    refine ⟨fun k d => decide (∃ h : k < 8, (⟨k, h⟩, d) ∈ chosen), ?_, ?_⟩
    · intro r hr _ _
      obtain ⟨x, _, hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
      simp [encodeWithList]
    rintro q hq z
    have : q = 0 := by simpa [encodeWithList] using hq
    subst q
    obtain ⟨⟨k, t⟩, ⟨hkt, x, hx, he⟩, hu⟩ := hcov z
    simp only [decide_eq_true_eq, cand_iff z]
    refine ⟨shift (-z) (k.val, t), ?_, ?_⟩
    · refine ⟨⟨k, hH _ hkt, rfl, x, hx, by simpa [shift] using he⟩, k.isLt, by simpa [shift] using hkt⟩
    · rintro p ⟨⟨k', _, hk'eq, y, hy, heq⟩, hlt, hmem⟩
      have hke : (⟨(shift z p).1, hlt⟩ : Fin 8) = k' := Fin.ext hk'eq.symm
      have hcov' : ∃ y ∈ s, (shift z p).2 + dihedral (⟨(shift z p).1, hlt⟩ : Fin 8).val y = z := by
        rw [hke]; exact ⟨y, hy, heq⟩
      have heq' := hu (⟨(shift z p).1, hlt⟩, (shift z p).2) ⟨hmem, hcov'⟩
      have hp1 : (shift z p).1 = k.val := congrArg (fun r : Fin 8 × Cell => r.1.val) heq'
      have hp2 : (shift z p).2 = t := congrArg Prod.snd heq'
      have hsp : shift z p = (k.val, t) := Prod.ext hp1 hp2
      rw [← shift_cancel z p, hsp]
  · rintro ⟨selected, _, h⟩
    let chosen : Set (Fin 8 × Cell) := {p | p.1 ∈ H ∧ selected p.1.val p.2 = true}
    refine ⟨chosen, fun p hp => hp.1, fun z => ?_⟩
    obtain ⟨p, ⟨hp, hsel⟩, hu⟩ := h 0 (by simp [encodeWithList]) z
    obtain ⟨k, hkH, hkeq, x, hx, he⟩ := (cand_iff z p).mp hp
    have hmem : (k, (shift z p).2) ∈ chosen := ⟨hkH, by rw [hkeq]; exact hsel⟩
    refine ⟨(k, (shift z p).2), ⟨hmem, x, hx, he⟩, ?_⟩
    rintro ⟨k', t'⟩ ⟨⟨hk'H, hk'sel⟩, y, hy, heq⟩
    have hsp : shift z (shift (-z) (k'.val, t')) = (k'.val, t') := by simp [shift]
    have hcand : shift (-z) (k'.val, t') ∈ candidates (encodeWithList H.toList s) 0 := by
      rw [cand_iff z]
      exact ⟨k', hk'H, by simp [hsp], y, hy, by simpa [hsp] using heq⟩
    have hsel' : selected (shift z (shift (-z) (k'.val, t'))).1
        (shift z (shift (-z) (k'.val, t'))).2 = true := by
      simpa [hsp] using hk'sel
    have eq := hu (shift (-z) (k'.val, t')) ⟨hcand, hsel'⟩
    have h1 : (k'.val, t') = shift z p := by rw [← hsp, eq]
    have hk1 : k'.val = k.val := (congrArg Prod.fst h1).trans hkeq.symm
    have ht1 : t' = (shift z p).2 := congrArg Prod.snd h1
    exact Prod.ext (Fin.ext hk1) ht1

theorem tilesWith_coRE (H : Finset (Fin 8)) : LeanWang.CoREPred (TilesWith H) := by
  have add : Primrec₂ (fun x y : Cell => x + y) := cell_add_primrec
  have neg : Primrec (fun x : Cell => -x) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) (int_negate_primrec.comp Primrec.snd)
  exact (LeanWang.REPred.comp (tileable_coRE add neg)
    (encodeWithList_primrec H.toList).to_comp).of_eq
    (fun s => not_congr (tilesWith_iff_tileable H s).symm)

theorem coREPred_or {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : LeanWang.CoREPred p) (hq : LeanWang.CoREPred q) :
    LeanWang.CoREPred (fun a => p a ∨ q a) := by
  have hbind : Partrec (fun a : α =>
      (Part.assert (¬ p a) fun _ => Part.some ()).bind fun _ =>
      (Part.assert (¬ q a) fun _ => Part.some ())) :=
    Partrec.bind hp (hq.comp Computable.fst)
  refine (Partrec.dom_re hbind).of_eq fun a => ?_
  simp [Part.assert, not_or]

theorem coREPred_exists_finset {α β : Type} [Primcodable α] [DecidableEq β]
    (S : Finset β) (p : β → α → Prop) (hp : ∀ b ∈ S, LeanWang.CoREPred (p b)) :
    LeanWang.CoREPred (fun a => ∃ b ∈ S, p b a) := by
  induction S using Finset.induction_on with
  | empty =>
    have hconst : Partrec (fun _ : α => Part.some ()) := (Computable.const ()).partrec
    exact (Partrec.dom_re hconst).of_eq fun a => by simp
  | @insert b T hb ih =>
    have h1 : LeanWang.CoREPred (p b) := hp b (Finset.mem_insert_self b T)
    have h2 : LeanWang.CoREPred (fun a => ∃ c ∈ T, p c a) :=
      ih fun c hc => hp c (Finset.mem_insert_of_mem hc)
    exact (coREPred_or h1 h2).of_eq fun a => by simp

/-! ### Part 2: Motions, `D₄`, and measure preservation on `Plane = ℝ × ℝ` -/

def d4Motion (k : Fin 8) : Motion where
  a := 0
  b := 0
  c := match k with | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => -1 | 7 => 0
  s := match k with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => -1
  d := if k.val < 4 then 1 else -1
  norm := by fin_cases k <;> norm_num
  sign := by fin_cases k <;> simp

theorem d4Motion_act_pt (k : Fin 8) (p : Cell) :
    (d4Motion k).act (pt p) = pt (dihedral k.val p) := by
  fin_cases k <;> simp [d4Motion, Motion.act, pt, dihedral, turns, linear, J]

def shiftMotion (x y : ℝ) : Motion where
  a := x
  b := y
  c := 1
  s := 0
  d := 1
  norm := by norm_num
  sign := .inl rfl

theorem shiftMotion_act (x y : ℝ) (z : Plane) :
    (shiftMotion x y).act z = (x + z.1, y + z.2) := by
  simp [shiftMotion, Motion.act]

def alignRot (M : Motion) : Motion where
  a := 0
  b := 0
  c := M.c
  s := -(M.d : ℝ) * M.s
  d := 1
  norm := by rcases M.sign with h | h <;> simp [h] <;> linarith [M.norm]
  sign := .inl rfl

private theorem home_apply (M : Motion) (z : Plane) : M.home z = M.act z := rfl

private theorem shift_act_pt (p : Cell) (w : Plane) :
    (shiftMotion (p.1 : ℝ) (p.2 : ℝ)).act w = (p.1 + w.1, p.2 + w.2) :=
  shiftMotion_act p.1 p.2 w

theorem alignRot_comp_aligned (M : Motion) :
    ((alignRot M).comp M).c = 1 ∧ ((alignRot M).comp M).s = 0 := by
  rcases M.sign with h | h <;>
    simp [alignRot, Motion.comp, h] <;>
    exact ⟨by linarith [M.norm], by ring⟩

theorem motion_ext_lin {M N : Motion} (hc : M.c = N.c) (hs : M.s = N.s) (hd : M.d = N.d) :
    M = (shiftMotion (M.a - N.a) (M.b - N.b)).comp N := by
  rcases M with ⟨ma, mb, mc, ms, md, mnorm, msign⟩
  rcases N with ⟨na, nb, nc, ns, nd, nnorm, nsign⟩
  dsimp at hc hs hd
  subst hc hs hd
  simp only [shiftMotion, Motion.comp, Motion.act]
  congr 1 <;> ring

theorem axisAligned_exists_d4 (M : Motion) (hcs : M.c * M.s = 0) :
    ∃ k : Fin 8, M.c = (d4Motion k).c ∧ M.s = (d4Motion k).s ∧ M.d = (d4Motion k).d := by
  rcases mul_eq_zero.mp hcs with hc0 | hs0
  · have hs1 : M.s = 1 ∨ M.s = -1 := by
      have : (M.s - 1) * (M.s + 1) = 0 := by nlinarith [M.norm]
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases M.sign with hd | hd <;> rcases hs1 with hs | hs
    · exact ⟨1, by simp [d4Motion, hc0], by simp [d4Motion, hs], by simp [d4Motion, hd]⟩
    · exact ⟨3, by simp [d4Motion, hc0], by simp [d4Motion, hs], by simp [d4Motion, hd]⟩
    · exact ⟨5, by simp [d4Motion, hc0], by simp [d4Motion, hs], by simp [d4Motion, hd]⟩
    · exact ⟨7, by simp [d4Motion, hc0], by simp [d4Motion, hs], by simp [d4Motion, hd]⟩
  · have hc1 : M.c = 1 ∨ M.c = -1 := by
      have : (M.c - 1) * (M.c + 1) = 0 := by nlinarith [M.norm]
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases M.sign with hd | hd <;> rcases hc1 with hc | hc
    · exact ⟨0, by simp [d4Motion, hc], by simp [d4Motion, hs0], by simp [d4Motion, hd]⟩
    · exact ⟨2, by simp [d4Motion, hc], by simp [d4Motion, hs0], by simp [d4Motion, hd]⟩
    · exact ⟨4, by simp [d4Motion, hc], by simp [d4Motion, hs0], by simp [d4Motion, hd]⟩
    · exact ⟨6, by simp [d4Motion, hc], by simp [d4Motion, hs0], by simp [d4Motion, hd]⟩

private def motionLinEquiv (M : Motion) : Plane ≃ₗ[ℝ] Plane where
  toFun z := ((M.d : ℝ) * (M.c * z.1 - M.s * z.2), M.s * z.1 + M.c * z.2)
  invFun z := ((M.d : ℝ) * (M.c * z.1 + (M.d : ℝ) * M.s * z.2),
               -(M.d : ℝ) * M.s * z.1 + M.c * z.2)
  map_add' z w := by ext <;> dsimp <;> ring
  map_smul' r z := by ext <;> dsimp <;> ring
  left_inv z := by
    rcases M.sign with h | h <;> ext <;> simp [h]
    all_goals first | linear_combination z.1 * M.norm | linear_combination z.2 * M.norm
  right_inv z := by
    rcases M.sign with h | h <;> ext <;> simp [h]
    all_goals first | linear_combination z.1 * M.norm | linear_combination z.2 * M.norm

private def motionLinIso (M : Motion) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![
    (M.d : ℝ) * (M.c * x 0 - M.s * x 1), M.s * x 0 + M.c * x 1]
  invFun x := WithLp.toLp 2 ![
    (M.d : ℝ) * (M.c * x 0 + (M.d : ℝ) * M.s * x 1), -(M.d : ℝ) * M.s * x 0 + M.c * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    rcases M.sign with h | h <;> fin_cases i <;> simp [h]
    all_goals first | linear_combination (x 0) * M.norm | linear_combination (x 1) * M.norm
  right_inv x := by
    ext i
    rcases M.sign with h | h <;> fin_cases i <;> simp [h]
    all_goals first | linear_combination (x 0) * M.norm | linear_combination (x 1) * M.norm
  norm_map' x := by
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    congr 1
    rcases M.sign with h | h <;> simp [h]
    all_goals linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * M.norm

private theorem motion_measurePreserving (M : Motion) :
    MeasurePreserving M.home volume volume := by
  let toEuc : Plane → EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  let ofEuc : EuclideanSpace ℝ (Fin 2) → Plane :=
    MeasurableEquiv.finTwoArrow (α := ℝ) ∘ WithLp.ofLp
  have hto : MeasurePreserving toEuc volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hof : MeasurePreserving ofEuc volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hl : MeasurePreserving (motionLinIso M) volume volume :=
    (motionLinIso M).measurePreserving
  have htr : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) => toEuc (M.a, M.b) + x)
      volume volume :=
    measurePreserving_add_left volume (toEuc (M.a, M.b))
  have heq : (M.home : Plane → Plane) =
      ofEuc ∘ (fun x => toEuc (M.a, M.b) + x) ∘ motionLinIso M ∘ toEuc := by
    funext z
    rw [home_apply]
    ext <;> (simp [Motion.act, toEuc, ofEuc, motionLinIso]; try ring)
  rw [heq]
  exact hof.comp (htr.comp (hl.comp hto))

/-! ### Part 3: Unit-square geometry, local finiteness, full coverage, orientation rigidity -/

private def unitSq : Set Plane := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
private def openUnitSq : Set Plane := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)

private theorem closure_openUnitSq : closure openUnitSq = unitSq := by
  unfold unitSq openUnitSq
  rw [closure_prod_eq, closure_Ioo (by norm_num)]

private theorem volume_openUnitSq : volume openUnitSq = 1 := by
  unfold openUnitSq
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

private theorem motion_dist (M : Motion) (z w : Plane) :
    (M.act z - M.act w).1 ^ 2 + (M.act z - M.act w).2 ^ 2 =
      (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := by
  rcases M.sign with h | h <;> simp [Motion.act, h]
  all_goals linear_combination ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) * M.norm

private theorem solid_eq_iUnion_unitSq (s : Shape) :
    solid s = ⋃ p ∈ s, ((shiftMotion (p.1 : ℝ) (p.2 : ℝ)).home '' unitSq) := by
  ext z
  simp only [mem_iUnion, solid, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    refine ⟨p, hp, (z.1 - p.1, z.2 - p.2), ?_, ?_⟩
    · rw [abs_le] at h1 h2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [home_apply, shift_act_pt]; ext <;> dsimp <;> ring
  · rintro ⟨p, hp, w, ⟨⟨hw1l, hw1u⟩, ⟨hw2l, hw2u⟩⟩, rfl⟩
    refine ⟨p, hp, ?_, ?_⟩
    · rw [home_apply, shift_act_pt]; dsimp; rw [abs_le]; constructor <;> linarith
    · rw [home_apply, shift_act_pt]; dsimp; rw [abs_le]; constructor <;> linarith

private structure SqTiling (Q : Set Motion) : Prop where
  disj : ∀ M₁ ∈ Q, ∀ M₂ ∈ Q, M₁ ≠ M₂ →
    Disjoint (M₁.home '' openUnitSq) (M₂.home '' openUnitSq)
  ae_cover : ∀ᵐ z : Plane, ∃ M ∈ Q, z ∈ M.home '' unitSq

private theorem sqTiling_local_finite {Q : Set Motion} (hQ : SqTiling Q) (R : ℝ) :
    {M ∈ Q | (M.home '' unitSq ∩ (Icc (-R) R ×ˢ Icc (-R) R)).Nonempty}.Finite := by
  let S := {M ∈ Q | (M.home '' unitSq ∩ (Icc (-R) R ×ˢ Icc (-R) R)).Nonempty}
  by_contra hinf
  have hR : 0 ≤ max R 0 := le_max_right R 0
  let B : ℝ := max R 0 + 2
  let box : Set Plane := Icc (-B) B ×ˢ Icc (-B) B
  have hsub : ∀ M ∈ S, M.home '' openUnitSq ⊆ box := by
    rintro M ⟨_, z, ⟨w₀, hw₀, rfl⟩, hzbox⟩ y ⟨w, hw, rfl⟩
    have hd := motion_dist M w w₀
    have hw01 : |w₀.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw₀.1.1], by linarith [hw₀.1.2]⟩
    have hw02 : |w₀.2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw₀.2.1], by linarith [hw₀.2.2]⟩
    have hw1 : |w.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hw2 : |w.2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hdiff : ((M.act w).1 - (M.act w₀).1) ^ 2 + ((M.act w).2 - (M.act w₀).2) ^ 2 ≤ 2 := by
      have h1 : |w.1 - w₀.1| ≤ 1 := by
        calc |w.1 - w₀.1| ≤ |w.1| + |w₀.1| := abs_sub _ _
          _ ≤ 1 / 2 + 1 / 2 := by linarith
          _ = 1 := by norm_num
      have h2 : |w.2 - w₀.2| ≤ 1 := by
        calc |w.2 - w₀.2| ≤ |w.2| + |w₀.2| := abs_sub _ _
          _ ≤ 1 / 2 + 1 / 2 := by linarith
          _ = 1 := by norm_num
      have hd' : ((M.act w).1 - (M.act w₀).1) ^ 2 + ((M.act w).2 - (M.act w₀).2) ^ 2 =
          (w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 := hd
      nlinarith [sq_abs (w.1 - w₀.1), sq_abs (w.2 - w₀.2),
        abs_nonneg (w.1 - w₀.1), abs_nonneg (w.2 - w₀.2)]
    have hd1 : |(M.act w).1 - (M.act w₀).1| ≤ 2 := by
      nlinarith [sq_abs ((M.act w).1 - (M.act w₀).1), abs_nonneg ((M.act w).1 - (M.act w₀).1),
        sq_nonneg ((M.act w).2 - (M.act w₀).2)]
    have hd2 : |(M.act w).2 - (M.act w₀).2| ≤ 2 := by
      nlinarith [sq_abs ((M.act w).2 - (M.act w₀).2), abs_nonneg ((M.act w).2 - (M.act w₀).2),
        sq_nonneg ((M.act w).1 - (M.act w₀).1)]
    rw [abs_le] at hd1 hd2
    have hleR : R ≤ max R 0 := le_max_left R 0
    rw [home_apply] at hzbox ⊢
    exact ⟨⟨by linarith [hzbox.1.1], by linarith [hzbox.1.2]⟩,
           ⟨by linarith [hzbox.2.1], by linarith [hzbox.2.2]⟩⟩
  let N : ℕ := Nat.ceil ((2 * B) ^ 2) + 1
  obtain ⟨F, hFsub, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N
  have hmeas (M : Motion) : MeasurableSet (M.home '' openUnitSq) :=
    (M.home.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).measurableSet
  have hvol (M : Motion) : volume (M.home '' openUnitSq) = 1 := by
    have hmp := motion_measurePreserving M
    calc volume (M.home '' openUnitSq)
        = volume (M.home ⁻¹' (M.home '' openUnitSq)) :=
          (hmp.measure_preimage (hmeas M).nullMeasurableSet).symm
      _ = volume openUnitSq := by rw [M.home.injective.preimage_image]
      _ = 1 := volume_openUnitSq
  have hdisj : Set.PairwiseDisjoint (F : Set Motion) (fun M => M.home '' openUnitSq) := by
    intro M₁ hM₁ M₂ hM₂ hne
    exact hQ.disj M₁ (hFsub hM₁).1 M₂ (hFsub hM₂).1 hne
  have hsum_le : ∑ M ∈ F, volume (M.home '' openUnitSq) ≤ volume box := by
    rw [← measure_biUnion_finset hdisj (fun M _ => hmeas M)]
    exact measure_mono (iUnion₂_subset fun M hM => hsub M (hFsub hM))
  have hlhs : ∑ M ∈ F, volume (M.home '' openUnitSq) = (N : ENNReal) := by
    simp [hvol, hFcard]
  have hrhs : volume box = ENNReal.ofReal ((2 * B) ^ 2) := by
    dsimp only [box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    have h2B : 0 ≤ 2 * B := by positivity
    rw [show B - -B = 2 * B by ring, ← ENNReal.ofReal_mul h2B, sq]
  rw [hlhs, hrhs] at hsum_le
  have hnat : (N : ℝ) ≤ (2 * B) ^ 2 := by
    have hfin : ENNReal.ofReal ((2 * B) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 := ENNReal.toReal_mono hfin hsum_le
    rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    exact h1
  have hlt : (2 * B) ^ 2 < (N : ℝ) := by
    have hceil : (2 * B) ^ 2 ≤ (Nat.ceil ((2 * B) ^ 2) : ℝ) := Nat.le_ceil _
    dsimp only [N]
    push_cast
    linarith
  linarith

private theorem sqTiling_full_cover {Q : Set Motion} (hQ : SqTiling Q) (z : Plane) :
    ∃ M ∈ Q, z ∈ M.home '' unitSq := by
  by_contra hnot
  push Not at hnot
  let R : ℝ := max |z.1| |z.2| + 1
  let box : Set Plane := Icc (-R) R ×ˢ Icc (-R) R
  let S := {M ∈ Q | (M.home '' unitSq ∩ box).Nonempty}
  have hSfin : S.Finite := sqTiling_local_finite hQ R
  let U : Set Plane := (Ioo (-R) R ×ˢ Ioo (-R) R) \ (⋃ M ∈ S, M.home '' unitSq)
  have hclosed : IsClosed (⋃ M ∈ S, M.home '' unitSq) :=
    hSfin.isClosed_biUnion fun M _ =>
      M.home.isClosedMap _ (isClosed_Icc.prod isClosed_Icc)
  have hUopen : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).sdiff hclosed
  have hzU : z ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_Ioo]; constructor <;> linarith [le_abs_self z.1, neg_le_abs z.1, le_max_left |z.1| |z.2|]
    · rw [mem_Ioo]; constructor <;> linarith [le_abs_self z.2, neg_le_abs z.2, le_max_right |z.1| |z.2|]
    · simp only [mem_iUnion, not_exists]
      intro M hM
      exact hnot M hM.1
  have hpos : volume U ≠ 0 := (hUopen.measure_pos volume ⟨z, hzU⟩).ne'
  have hsub_bad : U ⊆ {x | ¬ ∃ M ∈ Q, x ∈ M.home '' unitSq} := by
    rintro x ⟨hxbox, hxnot⟩ ⟨M, hMQ, hxM⟩
    have hxS : M ∈ S := ⟨hMQ, x, hxM, ⟨⟨hxbox.1.1.le, hxbox.1.2.le⟩, ⟨hxbox.2.1.le, hxbox.2.2.le⟩⟩⟩
    exact hxnot (mem_biUnion hxS hxM)
  have hzero : volume U = 0 := measure_mono_null hsub_bad (ae_iff.mp hQ.ae_cover)
  exact hpos hzero

private noncomputable def vertices (M : Motion) : Finset Plane :=
  letI := Classical.decEq Plane
  {M.act (-1 / 2, -1 / 2), M.act (-1 / 2, 1 / 2), M.act (1 / 2, -1 / 2), M.act (1 / 2, 1 / 2)}

private theorem axis_image_unitSq (N : Motion) (hcs : N.c * N.s = 0) :
    N.home '' unitSq = Icc (N.a - 1 / 2) (N.a + 1 / 2) ×ˢ Icc (N.b - 1 / 2) (N.b + 1 / 2) ∧
    N.home '' openUnitSq = Ioo (N.a - 1 / 2) (N.a + 1 / 2) ×ˢ Ioo (N.b - 1 / 2) (N.b + 1 / 2) := by
  obtain ⟨k, hkc, hks, hkd⟩ := axisAligned_exists_d4 N hcs
  constructor
  · ext p
    simp only [mem_image, unitSq, mem_prod, mem_Icc, home_apply]
    constructor
    · rintro ⟨w, ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, rfl⟩
      simp only [Motion.act, hkc, hks, hkd]
      fin_cases k <;> simp [d4Motion] <;> constructor <;> constructor <;> linarith
    · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      refine ⟨N.inv.act p, ?_, N.redo p⟩
      simp only [Motion.inv, Motion.act, hkc, hks, hkd]
      fin_cases k <;> simp [d4Motion] <;> constructor <;> constructor <;> linarith
  · ext p
    simp only [mem_image, openUnitSq, mem_prod, mem_Ioo, home_apply]
    constructor
    · rintro ⟨w, ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, rfl⟩
      simp only [Motion.act, hkc, hks, hkd]
      fin_cases k <;> simp [d4Motion] <;> constructor <;> constructor <;> linarith
    · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      refine ⟨N.inv.act p, ?_, N.redo p⟩
      simp only [Motion.inv, Motion.act, hkc, hks, hkd]
      fin_cases k <;> simp [d4Motion] <;> constructor <;> constructor <;> linarith

private theorem axis_nonvertex_inward {M : Motion} (hcs : M.c * M.s = 0) {z : Plane}
    (hz : z ∈ M.home '' unitSq) (hnotint : z ∉ M.home '' openUnitSq) (hnotv : z ∉ vertices M) :
    ∃ n : Plane, ((n = (1, 0) ∨ n = (-1, 0) ∨ n = (0, 1) ∨ n = (0, -1)) ∧
      ∃ ε > 0, ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < ε ^ 2 →
        w.1 * n.1 + w.2 * n.2 > 0 → z + w ∈ M.home '' openUnitSq) := by
  obtain ⟨k, hkc, hks, hkd⟩ := axisAligned_exists_d4 M hcs
  have himg := (axis_image_unitSq M hcs).1
  have hopen := (axis_image_unitSq M hcs).2
  have hne_v : ¬ ((z.1 = M.a - 1 / 2 ∨ z.1 = M.a + 1 / 2) ∧
                  (z.2 = M.b - 1 / 2 ∨ z.2 = M.b + 1 / 2)) := by
    rintro ⟨hx | hx, hy | hy⟩ <;> apply hnotv <;>
      simp only [vertices, Finset.mem_insert, Finset.mem_singleton, Motion.act, hkc, hks, hkd,
        Prod.ext_iff] <;>
      fin_cases k <;> simp [d4Motion] <;>
      first
      | left; constructor <;> linarith
      | (right; left; constructor <;> linarith)
      | (right; right; left; constructor <;> linarith)
      | (right; right; right; constructor <;> linarith)
  rw [himg] at hz
  rw [hopen] at hnotint ⊢
  rcases hz with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  have hbd : z.1 = M.a - 1 / 2 ∨ z.1 = M.a + 1 / 2 ∨ z.2 = M.b - 1 / 2 ∨ z.2 = M.b + 1 / 2 := by
    by_contra hall
    push Not at hall
    exact hnotint ⟨⟨lt_of_le_of_ne h1l (Ne.symm hall.1), lt_of_le_of_ne h1u hall.2.1⟩,
                   ⟨lt_of_le_of_ne h2l (Ne.symm hall.2.2.1), lt_of_le_of_ne h2u hall.2.2.2⟩⟩
  rcases hbd with hx | hx | hy | hy
  · have hy1 : M.b - 1 / 2 < z.2 := lt_of_le_of_ne h2l (fun h => hne_v ⟨.inl hx, .inl h.symm⟩)
    have hy2 : z.2 < M.b + 1 / 2 := lt_of_le_of_ne h2u (fun h => hne_v ⟨.inl hx, .inr h⟩)
    let ε := min (min (z.2 - (M.b - 1 / 2)) ((M.b + 1 / 2) - z.2)) (1 / 2)
    have hε : 0 < ε := by positivity
    refine ⟨(1, 0), .inl rfl, ε, hε, fun w hw hwn => ?_⟩
    dsimp only at hwn
    have hw1 : |w.1| < ε := by nlinarith [sq_abs w.1, abs_nonneg w.1, sq_nonneg w.2]
    have hw2 : |w.2| < ε := by nlinarith [sq_abs w.2, abs_nonneg w.2, sq_nonneg w.1]
    rw [abs_lt] at hw1 hw2
    have hε1 : ε ≤ z.2 - (M.b - 1 / 2) := (min_le_left _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ (M.b + 1 / 2) - z.2 := (min_le_left _ _).trans (min_le_right _ _)
    have hε3 : ε ≤ 1 / 2 := min_le_right _ _
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  · have hy1 : M.b - 1 / 2 < z.2 := lt_of_le_of_ne h2l (fun h => hne_v ⟨.inr hx, .inl h.symm⟩)
    have hy2 : z.2 < M.b + 1 / 2 := lt_of_le_of_ne h2u (fun h => hne_v ⟨.inr hx, .inr h⟩)
    let ε := min (min (z.2 - (M.b - 1 / 2)) ((M.b + 1 / 2) - z.2)) (1 / 2)
    have hε : 0 < ε := by positivity
    refine ⟨(-1, 0), .inr (.inl rfl), ε, hε, fun w hw hwn => ?_⟩
    dsimp only at hwn
    have hw1 : |w.1| < ε := by nlinarith [sq_abs w.1, abs_nonneg w.1, sq_nonneg w.2]
    have hw2 : |w.2| < ε := by nlinarith [sq_abs w.2, abs_nonneg w.2, sq_nonneg w.1]
    rw [abs_lt] at hw1 hw2
    have hε1 : ε ≤ z.2 - (M.b - 1 / 2) := (min_le_left _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ (M.b + 1 / 2) - z.2 := (min_le_left _ _).trans (min_le_right _ _)
    have hε3 : ε ≤ 1 / 2 := min_le_right _ _
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  · have hx1 : M.a - 1 / 2 < z.1 := lt_of_le_of_ne h1l (fun h => hne_v ⟨.inl h.symm, .inl hy⟩)
    have hx2 : z.1 < M.a + 1 / 2 := lt_of_le_of_ne h1u (fun h => hne_v ⟨.inr h, .inl hy⟩)
    let ε := min (min (z.1 - (M.a - 1 / 2)) ((M.a + 1 / 2) - z.1)) (1 / 2)
    have hε : 0 < ε := by positivity
    refine ⟨(0, 1), .inr (.inr (.inl rfl)), ε, hε, fun w hw hwn => ?_⟩
    dsimp only at hwn
    have hw1 : |w.1| < ε := by nlinarith [sq_abs w.1, abs_nonneg w.1, sq_nonneg w.2]
    have hw2 : |w.2| < ε := by nlinarith [sq_abs w.2, abs_nonneg w.2, sq_nonneg w.1]
    rw [abs_lt] at hw1 hw2
    have hε1 : ε ≤ z.1 - (M.a - 1 / 2) := (min_le_left _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ (M.a + 1 / 2) - z.1 := (min_le_left _ _).trans (min_le_right _ _)
    have hε3 : ε ≤ 1 / 2 := min_le_right _ _
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  · have hx1 : M.a - 1 / 2 < z.1 := lt_of_le_of_ne h1l (fun h => hne_v ⟨.inl h.symm, .inr hy⟩)
    have hx2 : z.1 < M.a + 1 / 2 := lt_of_le_of_ne h1u (fun h => hne_v ⟨.inr h, .inr hy⟩)
    let ε := min (min (z.1 - (M.a - 1 / 2)) ((M.a + 1 / 2) - z.1)) (1 / 2)
    have hε : 0 < ε := by positivity
    refine ⟨(0, -1), .inr (.inr (.inr rfl)), ε, hε, fun w hw hwn => ?_⟩
    dsimp only at hwn
    have hw1 : |w.1| < ε := by nlinarith [sq_abs w.1, abs_nonneg w.1, sq_nonneg w.2]
    have hw2 : |w.2| < ε := by nlinarith [sq_abs w.2, abs_nonneg w.2, sq_nonneg w.1]
    rw [abs_lt] at hw1 hw2
    have hε1 : ε ≤ z.1 - (M.a - 1 / 2) := (min_le_left _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ (M.a + 1 / 2) - z.1 := (min_le_left _ _).trans (min_le_right _ _)
    have hε3 : ε ≤ 1 / 2 := min_le_right _ _
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

private theorem nonvertex_contact_aligns {M₁ M₂ : Motion}
    (hdisj : Disjoint (M₁.home '' openUnitSq) (M₂.home '' openUnitSq))
    (h1 : M₁.c * M₁.s = 0) {z : Plane}
    (hz1 : z ∈ M₁.home '' unitSq) (hz2 : z ∈ M₂.home '' unitSq)
    (hv1 : z ∉ vertices M₁) (hv2 : z ∉ vertices M₂) : M₂.c * M₂.s = 0 := by
  have hnotint1 : z ∉ M₁.home '' openUnitSq := by
    intro hzi
    have hcl : z ∈ closure (M₂.home '' openUnitSq) := by
      rw [← M₂.home.image_closure, closure_openUnitSq]; exact hz2
    have hop : IsOpen (M₁.home '' openUnitSq) :=
      M₁.home.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hcl _ hop hzi
    exact disjoint_left.mp hdisj hy1 hy2
  have hnotint2 : z ∉ M₂.home '' openUnitSq := by
    intro hzi
    have hcl : z ∈ closure (M₁.home '' openUnitSq) := by
      rw [← M₁.home.image_closure, closure_openUnitSq]; exact hz1
    have hop : IsOpen (M₂.home '' openUnitSq) :=
      M₂.home.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
    obtain ⟨y, hy2, hy1⟩ := mem_closure_iff.mp hcl _ hop hzi
    exact disjoint_left.mp hdisj hy1 hy2
  obtain ⟨n₁, hn₁_axis, ε₁, hε₁, hhalf₁⟩ := axis_nonvertex_inward h1 hz1 hnotint1 hv1
  let z' := M₂.inv.act z
  have hz' : z' ∈ (shiftMotion 0 0).home '' unitSq := by
    refine ⟨z', ?_, by rw [home_apply, shiftMotion_act]; simp⟩
    obtain ⟨w, hw, hzw⟩ := hz2
    rw [home_apply] at hzw
    simpa [z', ← hzw, M₂.undo] using hw
  have hnotint' : z' ∉ (shiftMotion 0 0).home '' openUnitSq := by
    intro ⟨w, hw, hwe⟩
    apply hnotint2
    refine ⟨w, hw, ?_⟩
    rw [home_apply, shiftMotion_act] at hwe
    have hwz : w = z' := by simpa using hwe
    rw [hwz, home_apply]; exact M₂.redo z
  have hnotv' : z' ∉ vertices (shiftMotion 0 0) := by
    intro hv'
    apply hv2
    simp only [vertices, shiftMotion, Motion.act, Finset.mem_insert, Finset.mem_singleton] at hv'
    simp only [vertices, Finset.mem_insert, Finset.mem_singleton]
    rcases hv' with h | h | h | h
    · left; have h1' := congrArg M₂.act h; rw [M₂.redo] at h1'; convert h1' using 2; norm_num
    · right; left; have h1' := congrArg M₂.act h; rw [M₂.redo] at h1'; convert h1' using 2; norm_num
    · right; right; left; have h1' := congrArg M₂.act h; rw [M₂.redo] at h1'; convert h1' using 2; norm_num
    · right; right; right; have h1' := congrArg M₂.act h; rw [M₂.redo] at h1'; convert h1' using 2; norm_num
  obtain ⟨n₂', hn₂'_axis, ε₂, hε₂, hhalf₂'⟩ :=
    axis_nonvertex_inward (by simp [shiftMotion]) hz' hnotint' hnotv'
  let L₂ := motionLinEquiv M₂
  let n₂ : Plane := L₂ n₂'
  have hn₂_norm : n₂.1 ^ 2 + n₂.2 ^ 2 = 1 := by
    rcases hn₂'_axis with rfl | rfl | rfl | rfl <;>
      rcases M₂.sign with hd | hd <;>
      simp [n₂, L₂, motionLinEquiv, hd] <;>
      linarith [M₂.norm]
  have hn₁_norm : n₁.1 ^ 2 + n₁.2 ^ 2 = 1 := by
    rcases hn₁_axis with rfl | rfl | rfl | rfl <;> norm_num
  have hhalf₂ : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < ε₂ ^ 2 →
      w.1 * n₂.1 + w.2 * n₂.2 > 0 → z + w ∈ M₂.home '' openUnitSq := by
    intro w hw hwn
    let w' := L₂.symm w
    have hw'_sq : w'.1 ^ 2 + w'.2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
      rcases M₂.sign with hd | hd <;> simp [w', L₂, motionLinEquiv, hd]
      all_goals linear_combination (w.1 ^ 2 + w.2 ^ 2) * M₂.norm
    have hw'_dot : w'.1 * n₂'.1 + w'.2 * n₂'.2 = w.1 * n₂.1 + w.2 * n₂.2 := by
      rcases M₂.sign with hd | hd <;> simp [w', n₂, L₂, motionLinEquiv, hd]
      all_goals ring
    have hmem' := hhalf₂' w' (by linarith) (by linarith)
    obtain ⟨u, hu, hue⟩ := hmem'
    rw [home_apply, shiftMotion_act] at hue
    have huz : u = z' + w' := by simpa using hue
    refine ⟨u, hu, ?_⟩
    rw [huz, home_apply]
    have hadd : M₂.act (z' + w') = M₂.act z' + L₂ w' := by
      simp [Motion.act, L₂, motionLinEquiv, Prod.ext_iff]; constructor <;> ring
    rw [hadd, M₂.redo, L₂.apply_symm_apply]
  have hsum0 : n₁ + n₂ = (0, 0) := by
    by_contra hne
    have hnsq : (n₁.1 + n₂.1) ^ 2 + (n₁.2 + n₂.2) ^ 2 > 0 := by
      by_contra hle
      push Not at hle
      have h1z : n₁.1 + n₂.1 = 0 := by nlinarith
      have h2z : n₁.2 + n₂.2 = 0 := by nlinarith
      exact hne (Prod.ext h1z h2z)
    have hdot : 1 + (n₁.1 * n₂.1 + n₁.2 * n₂.2) > 0 := by nlinarith
    let ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    let δ := ε / 4
    have hδ : 0 < δ := by positivity
    let w : Plane := (δ * (n₁.1 + n₂.1), δ * (n₁.2 + n₂.2))
    have hw_sq : w.1 ^ 2 + w.2 ^ 2 < ε ^ 2 := by
      have hbound : (n₁.1 + n₂.1) ^ 2 + (n₁.2 + n₂.2) ^ 2 ≤ 4 := by
        nlinarith [sq_nonneg (n₁.1 - n₂.1), sq_nonneg (n₁.2 - n₂.2), hn₁_norm, hn₂_norm]
      have hw_eq : w.1 ^ 2 + w.2 ^ 2 = δ ^ 2 * ((n₁.1 + n₂.1) ^ 2 + (n₁.2 + n₂.2) ^ 2) := by
        dsimp [w]; ring
      have h4 : δ ^ 2 * ((n₁.1 + n₂.1) ^ 2 + (n₁.2 + n₂.2) ^ 2) ≤ 4 * δ ^ 2 := by nlinarith
      have hlt : 4 * δ ^ 2 < ε ^ 2 := by dsimp [δ]; nlinarith
      linarith
    have hw1 : w.1 * n₁.1 + w.2 * n₁.2 > 0 := by
      have : w.1 * n₁.1 + w.2 * n₁.2 = δ * (1 + (n₁.1 * n₂.1 + n₁.2 * n₂.2)) := by
        dsimp [w]; linear_combination δ * hn₁_norm
      rw [this]; exact mul_pos hδ hdot
    have hw2 : w.1 * n₂.1 + w.2 * n₂.2 > 0 := by
      have : w.1 * n₂.1 + w.2 * n₂.2 = δ * (1 + (n₁.1 * n₂.1 + n₁.2 * n₂.2)) := by
        dsimp [w]; linear_combination δ * hn₂_norm
      rw [this]; exact mul_pos hδ hdot
    have hm1 := hhalf₁ w (lt_of_lt_of_le hw_sq (pow_le_pow_left₀ hε.le (min_le_left _ _) 2)) hw1
    have hm2 := hhalf₂ w (lt_of_lt_of_le hw_sq (pow_le_pow_left₀ hε.le (min_le_right _ _) 2)) hw2
    exact disjoint_left.mp hdisj hm1 hm2
  have h1z : n₂.1 = -n₁.1 := by have := congrArg Prod.fst hsum0; dsimp at this; linarith
  have h2z : n₂.2 = -n₁.2 := by have := congrArg Prod.snd hsum0; dsimp at this; linarith
  have hn₂_prod : n₂.1 * n₂.2 = 0 := by
    rw [h1z, h2z]
    rcases hn₁_axis with rfl | rfl | rfl | rfl <;> norm_num
  rcases hn₂'_axis with rfl | rfl | rfl | rfl <;>
    rcases M₂.sign with hd | hd <;>
    simp [n₂, L₂, motionLinEquiv, hd] at hn₂_prod <;>
    rcases hn₂_prod with h | h <;> simp [h]

private theorem segment_preserves_axis {Q : Set Motion} (hQ : SqTiling Q)
    (F : Finset Motion) (hFQ : ∀ M ∈ F, M ∈ Q)
    {p q : Plane}
    (hcov : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ M ∈ F, ((1 - τ) * p.1 + τ * q.1, (1 - τ) * p.2 + τ * q.2) ∈ M.home '' unitSq)
    (hnov : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ M ∈ F, ((1 - τ) * p.1 + τ * q.1, (1 - τ) * p.2 + τ * q.2) ∉ vertices M)
    {M₀ M₁ : Motion} (hM₀ : M₀ ∈ F) (hM₁ : M₁ ∈ F)
    (hp : p ∈ M₀.home '' unitSq) (hq : q ∈ M₁.home '' unitSq)
    (h0 : M₀.c * M₀.s = 0) : M₁.c * M₁.s = 0 := by
  let γ : ℝ → Plane := fun τ => ((1 - τ) * p.1 + τ * q.1, (1 - τ) * p.2 + τ * q.2)
  have hγ : Continuous γ := by unfold γ; fun_prop
  let K₁ : Set ℝ := Icc (0 : ℝ) 1 ∩ ⋃ M ∈ F.filter (fun M => M.c * M.s = 0), γ ⁻¹' (M.home '' unitSq)
  let K₂ : Set ℝ := Icc (0 : ℝ) 1 ∩ ⋃ M ∈ F.filter (fun M => M.c * M.s ≠ 0), γ ⁻¹' (M.home '' unitSq)
  have hK₁_cl : IsClosed K₁ :=
    isClosed_Icc.inter ((F.filter _).finite_toSet.isClosed_biUnion fun M _ =>
      (M.home.isClosedMap _ (isClosed_Icc.prod isClosed_Icc)).preimage hγ)
  have hK₂_cl : IsClosed K₂ :=
    isClosed_Icc.inter ((F.filter _).finite_toSet.isClosed_biUnion fun M _ =>
      (M.home.isClosedMap _ (isClosed_Icc.prod isClosed_Icc)).preimage hγ)
  have h0K₁ : (0 : ℝ) ∈ K₁ := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [mem_iUnion, Finset.mem_filter]
    exact ⟨M₀, ⟨hM₀, h0⟩, by simpa [γ] using hp⟩
  by_contra h1ne
  have h1K₂ : (1 : ℝ) ∈ K₂ := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    simp only [mem_iUnion, Finset.mem_filter]
    exact ⟨M₁, ⟨hM₁, h1ne⟩, by simpa [γ] using hq⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ K₁ ∪ K₂ := by
    intro τ hτ
    obtain ⟨M, hMF, hMγ⟩ := hcov τ hτ
    by_cases hcs : M.c * M.s = 0
    · left; refine ⟨hτ, ?_⟩; simp only [mem_iUnion, Finset.mem_filter]; exact ⟨M, ⟨hMF, hcs⟩, hMγ⟩
    · right; refine ⟨hτ, ?_⟩; simp only [mem_iUnion, Finset.mem_filter]; exact ⟨M, ⟨hMF, hcs⟩, hMγ⟩
  have hconn := isConnected_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
  have hmeet : (Icc (0 : ℝ) 1 ∩ (K₁ ∩ K₂)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : ∀ τ ∈ Icc (0 : ℝ) 1, ¬ (τ ∈ K₁ ∧ τ ∈ K₂) := fun τ hτ h => by
      have : τ ∈ Icc (0 : ℝ) 1 ∩ (K₁ ∩ K₂) := ⟨hτ, h⟩
      rwa [hempty] at this
    have hopen_sub : Icc (0 : ℝ) 1 ⊆ K₂ᶜ ∪ K₁ᶜ := fun τ hτ => by
      by_cases h2 : τ ∈ K₂
      · exact .inr fun h1 => hdisj τ hτ ⟨h1, h2⟩
      · exact .inl h2
    have hne1 : (Icc (0 : ℝ) 1 ∩ K₂ᶜ).Nonempty :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, fun h02 => hdisj 0 ⟨le_rfl, zero_le_one⟩ ⟨h0K₁, h02⟩⟩
    have hne2 : (Icc (0 : ℝ) 1 ∩ K₁ᶜ).Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, fun h11 => hdisj 1 ⟨zero_le_one, le_rfl⟩ ⟨h11, h1K₂⟩⟩
    obtain ⟨τ, hτ, hnot2, hnot1⟩ :=
      hconn.2 K₂ᶜ K₁ᶜ hK₂_cl.isOpen_compl hK₁_cl.isOpen_compl hopen_sub hne1 hne2
    rcases hsub hτ with h1 | h2
    · exact hnot1 h1
    · exact hnot2 h2
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hmeet
  simp only [K₁, K₂, mem_inter_iff, mem_iUnion, Finset.mem_filter] at hτ1 hτ2
  obtain ⟨_, A₁, ⟨hA₁F, hA₁cs⟩, hA₁γ⟩ := hτ1
  obtain ⟨_, A₂, ⟨hA₂F, hA₂cs⟩, hA₂γ⟩ := hτ2
  have hne : A₁ ≠ A₂ := fun h => hA₂cs (h ▸ hA₁cs)
  exact hA₂cs (nonvertex_contact_aligns (hQ.disj A₁ (hFQ A₁ hA₁F) A₂ (hFQ A₂ hA₂F) hne)
    hA₁cs hA₁γ hA₂γ (hnov τ hτ A₁ hA₁F) (hnov τ hτ A₂ hA₂F))

private theorem sqTiling_all_axis {Q : Set Motion} (hQ : SqTiling Q)
    {M₀ : Motion} (hM₀ : M₀ ∈ Q) (h0 : M₀.c * M₀.s = 0) :
    ∀ M ∈ Q, M.c * M.s = 0 := by
  classical
  intro M hM
  by_cases heq : M = M₀
  · exact heq ▸ h0
  let a : Plane := (M₀.a, M₀.b)
  let b : Plane := (M.a, M.b)
  have ha0 : a ∈ M₀.home '' openUnitSq := by
    refine ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    change M₀.act (0, 0) = a; simp [a, Motion.act]
  have hb0 : b ∈ M.home '' openUnitSq := by
    refine ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    change M.act (0, 0) = b; simp [b, Motion.act]
  have hab : a ≠ b := fun h => disjoint_left.mp (hQ.disj M₀ hM₀ M hM (Ne.symm heq)) ha0 (h ▸ hb0)
  let R : ℝ := max |a.1| |a.2| + max |b.1| |b.2| + (|b.1 - a.1| + |b.2 - a.2|) + 5
  let box : Set Plane := Icc (-R) R ×ˢ Icc (-R) R
  let S := {N ∈ Q | (N.home '' unitSq ∩ box).Nonempty}
  have hSfin : S.Finite := sqTiling_local_finite hQ R
  let F : Finset Motion := hSfin.toFinset
  have hFQ : ∀ N ∈ F, N ∈ Q := fun N hN => (hSfin.mem_toFinset.mp hN).1
  have hbox_sub (p : Plane) (hp : p ∈ box) : ∃ N ∈ F, p ∈ N.home '' unitSq := by
    obtain ⟨N, hNQ, hpN⟩ := sqTiling_full_cover hQ p
    exact ⟨N, hSfin.mem_toFinset.mpr ⟨hNQ, p, hpN, hp⟩, hpN⟩
  have hopen_sub_unit : openUnitSq ⊆ unitSq :=
    fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hM₀F : M₀ ∈ F := by
    have ha_box : a ∈ box := by
      have : 0 ≤ max |b.1| |b.2| := le_trans (abs_nonneg _) (le_max_left _ _)
      have : 0 ≤ |b.1 - a.1| + |b.2 - a.2| := by positivity
      exact ⟨⟨by linarith [neg_le_abs a.1, le_max_left |a.1| |a.2|],
              by linarith [le_abs_self a.1, le_max_left |a.1| |a.2|]⟩,
             ⟨by linarith [neg_le_abs a.2, le_max_right |a.1| |a.2|],
              by linarith [le_abs_self a.2, le_max_right |a.1| |a.2|]⟩⟩
    exact hSfin.mem_toFinset.mpr ⟨hM₀, a, image_mono hopen_sub_unit ha0, ha_box⟩
  have hMF : M ∈ F := by
    have hb_box : b ∈ box := by
      have : 0 ≤ max |a.1| |a.2| := le_trans (abs_nonneg _) (le_max_left _ _)
      have : 0 ≤ |b.1 - a.1| + |b.2 - a.2| := by positivity
      exact ⟨⟨by linarith [neg_le_abs b.1, le_max_left |b.1| |b.2|],
              by linarith [le_abs_self b.1, le_max_left |b.1| |b.2|]⟩,
             ⟨by linarith [neg_le_abs b.2, le_max_right |b.1| |b.2|],
              by linarith [le_abs_self b.2, le_max_right |b.1| |b.2|]⟩⟩
    exact hSfin.mem_toFinset.mpr ⟨hM, b, image_mono hopen_sub_unit hb0, hb_box⟩
  let V : Finset Plane := F.biUnion vertices
  have ha_notV : a ∉ V := by
    intro hv
    obtain ⟨N, hNF, haN⟩ := Finset.mem_biUnion.mp hv
    have hcl : a ∈ N.home '' unitSq := by
      simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at haN
      rcases haN with h | h | h | h <;> rw [h] <;>
        exact ⟨_, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
    by_cases hNM : N = M₀
    · subst hNM
      have ha_pre : N.inv.act a = (0, 0) := by
        have : N.act (0, 0) = a := by simp [a, Motion.act]
        rw [← this, N.undo]
      simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at haN
      rcases haN with h | h | h | h <;>
        (have h1 := congrArg N.inv.act h; rw [ha_pre, N.undo] at h1;
         simp [Prod.ext_iff] at h1; try norm_num at h1)
    · have hcl' : a ∈ closure (N.home '' openUnitSq) := by
        rw [← N.home.image_closure, closure_openUnitSq]; exact hcl
      have hop : IsOpen (M₀.home '' openUnitSq) :=
        M₀.home.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
      obtain ⟨y, hy0, hyN⟩ := mem_closure_iff.mp hcl' _ hop ha0
      exact disjoint_left.mp (hQ.disj M₀ hM₀ N (hFQ N hNF) (Ne.symm hNM)) hy0 hyN
  have hb_notV : b ∉ V := by
    intro hv
    obtain ⟨N, hNF, hbN⟩ := Finset.mem_biUnion.mp hv
    have hcl : b ∈ N.home '' unitSq := by
      simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hbN
      rcases hbN with h | h | h | h <;> rw [h] <;>
        exact ⟨_, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
    by_cases hNM : N = M
    · subst hNM
      have hb_pre : N.inv.act b = (0, 0) := by
        have : N.act (0, 0) = b := by simp [b, Motion.act]
        rw [← this, N.undo]
      simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hbN
      rcases hbN with h | h | h | h <;>
        (have h1 := congrArg N.inv.act h; rw [hb_pre, N.undo] at h1;
         simp [Prod.ext_iff] at h1; try norm_num at h1)
    · have hcl' : b ∈ closure (N.home '' openUnitSq) := by
        rw [← N.home.image_closure, closure_openUnitSq]; exact hcl
      have hop : IsOpen (M.home '' openUnitSq) :=
        M.home.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
      obtain ⟨y, hy0, hyN⟩ := mem_closure_iff.mp hcl' _ hop hb0
      exact disjoint_left.mp (hQ.disj M hM N (hFQ N hNF) (Ne.symm hNM)) hy0 hyN
  -- Choose t ∈ [0, 1] avoiding all vertices V on both segments a → c(t) and c(t) → b.
  let c : ℝ → Plane := fun t => ((a.1 + b.1) / 2 - t * (b.2 - a.2), (a.2 + b.2) / 2 + t * (b.1 - a.1))
  have hnorm_ab : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 > 0 := by
    by_contra hle; push Not at hle
    exact hab (Prod.ext (by nlinarith) (by nlinarith))
  have bad_fin (v : Plane) (hv : v ∈ V) :
      {t : ℝ | (∃ τ ∈ Icc (0 : ℝ) 1, ((1 - τ) * a.1 + τ * (c t).1, (1 - τ) * a.2 + τ * (c t).2) = v) ∨
               (∃ τ ∈ Icc (0 : ℝ) 1, ((1 - τ) * (c t).1 + τ * b.1, (1 - τ) * (c t).2 + τ * b.2) = v)}.Finite := by
    have hva : v ≠ a := fun h => ha_notV (h ▸ hv)
    have hvb : v ≠ b := fun h => hb_notV (h ▸ hv)
    apply Set.Finite.union
    · apply Set.Subsingleton.finite
      rintro t₁ ⟨τ₁, hτ₁, he₁⟩ t₂ ⟨τ₂, hτ₂, he₂⟩
      have hτ₁0 : τ₁ ≠ 0 := by
        rintro rfl; simp at he₁; exact hva he₁.symm
      have hτ₂0 : τ₂ ≠ 0 := by
        rintro rfl; simp at he₂; exact hva he₂.symm
      have hx1 : (v.1 - a.1) = τ₁ * ((c t₁).1 - a.1) := by
        have := congrArg Prod.fst he₁; dsimp at this; linarith
      have hy1 : (v.2 - a.2) = τ₁ * ((c t₁).2 - a.2) := by
        have := congrArg Prod.snd he₁; dsimp at this; linarith
      have hx2 : (v.1 - a.1) = τ₂ * ((c t₂).1 - a.1) := by
        have := congrArg Prod.fst he₂; dsimp at this; linarith
      have hy2 : (v.2 - a.2) = τ₂ * ((c t₂).2 - a.2) := by
        have := congrArg Prod.snd he₂; dsimp at this; linarith
      have hdet0 : ((c t₁).1 - a.1) * ((c t₂).2 - a.2) - ((c t₁).2 - a.2) * ((c t₂).1 - a.1) = 0 := by
        have hmul : τ₁ * τ₂ * (((c t₁).1 - a.1) * ((c t₂).2 - a.2) -
            ((c t₁).2 - a.2) * ((c t₂).1 - a.1)) = 0 := by
          calc τ₁ * τ₂ * (((c t₁).1 - a.1) * ((c t₂).2 - a.2) -
                ((c t₁).2 - a.2) * ((c t₂).1 - a.1))
              = (τ₁ * ((c t₁).1 - a.1)) * (τ₂ * ((c t₂).2 - a.2)) -
                (τ₁ * ((c t₁).2 - a.2)) * (τ₂ * ((c t₂).1 - a.1)) := by ring
            _ = (v.1 - a.1) * (v.2 - a.2) - (v.2 - a.2) * (v.1 - a.1) := by
                rw [← hx1, ← hy1, ← hx2, ← hy2]
            _ = 0 := by ring
        have hτ12 : τ₁ * τ₂ ≠ 0 := mul_ne_zero hτ₁0 hτ₂0
        exact (mul_eq_zero.mp hmul).resolve_left hτ12
      have hdet_eval : ((c t₁).1 - a.1) * ((c t₂).2 - a.2) - ((c t₁).2 - a.2) * ((c t₂).1 - a.1) =
          (t₂ - t₁) / 2 * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
        simp only [c]; ring
      rw [hdet_eval] at hdet0
      have : (t₂ - t₁) / 2 = 0 := (mul_eq_zero.mp hdet0).resolve_right hnorm_ab.ne'
      linarith
    · apply Set.Subsingleton.finite
      rintro t₁ ⟨τ₁, hτ₁, he₁⟩ t₂ ⟨τ₂, hτ₂, he₂⟩
      have hτ₁1 : 1 - τ₁ ≠ 0 := by
        intro h; have h1 : τ₁ = 1 := by linarith
        subst h1; simp at he₁; exact hvb he₁.symm
      have hτ₂1 : 1 - τ₂ ≠ 0 := by
        intro h; have h1 : τ₂ = 1 := by linarith
        subst h1; simp at he₂; exact hvb he₂.symm
      have hx1 : (v.1 - b.1) = (1 - τ₁) * ((c t₁).1 - b.1) := by
        have := congrArg Prod.fst he₁; dsimp at this; linarith
      have hy1 : (v.2 - b.2) = (1 - τ₁) * ((c t₁).2 - b.2) := by
        have := congrArg Prod.snd he₁; dsimp at this; linarith
      have hx2 : (v.1 - b.1) = (1 - τ₂) * ((c t₂).1 - b.1) := by
        have := congrArg Prod.fst he₂; dsimp at this; linarith
      have hy2 : (v.2 - b.2) = (1 - τ₂) * ((c t₂).2 - b.2) := by
        have := congrArg Prod.snd he₂; dsimp at this; linarith
      have hdet0 : ((c t₁).1 - b.1) * ((c t₂).2 - b.2) - ((c t₁).2 - b.2) * ((c t₂).1 - b.1) = 0 := by
        have hmul : (1 - τ₁) * (1 - τ₂) * (((c t₁).1 - b.1) * ((c t₂).2 - b.2) -
            ((c t₁).2 - b.2) * ((c t₂).1 - b.1)) = 0 := by
          calc (1 - τ₁) * (1 - τ₂) * (((c t₁).1 - b.1) * ((c t₂).2 - b.2) -
                ((c t₁).2 - b.2) * ((c t₂).1 - b.1))
              = ((1 - τ₁) * ((c t₁).1 - b.1)) * ((1 - τ₂) * ((c t₂).2 - b.2)) -
                ((1 - τ₁) * ((c t₁).2 - b.2)) * ((1 - τ₂) * ((c t₂).1 - b.1)) := by ring
            _ = (v.1 - b.1) * (v.2 - b.2) - (v.2 - b.2) * (v.1 - b.1) := by
                rw [← hx1, ← hy1, ← hx2, ← hy2]
            _ = 0 := by ring
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hτ₁1 hτ₂1)
      have hdet_eval : ((c t₁).1 - b.1) * ((c t₂).2 - b.2) - ((c t₁).2 - b.2) * ((c t₂).1 - b.1) =
          (t₁ - t₂) / 2 * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
        simp only [c]; ring
      rw [hdet_eval] at hdet0
      have : (t₁ - t₂) / 2 = 0 := (mul_eq_zero.mp hdet0).resolve_right hnorm_ab.ne'
      linarith
  have hall_fin : (⋃ v ∈ V,
      {t : ℝ | (∃ τ ∈ Icc (0 : ℝ) 1, ((1 - τ) * a.1 + τ * (c t).1, (1 - τ) * a.2 + τ * (c t).2) = v) ∨
               (∃ τ ∈ Icc (0 : ℝ) 1, ((1 - τ) * (c t).1 + τ * b.1, (1 - τ) * (c t).2 + τ * b.2) = v)}).Finite :=
    V.finite_toSet.biUnion bad_fin
  have hI_inf : (Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
  obtain ⟨t, htI, htgood⟩ := (hI_inf.sdiff hall_fin).nonempty
  have hct_box : c t ∈ box := by
    have ht0 : 0 ≤ t := htI.1
    have ht1 : t ≤ 1 := htI.2
    have h1 : |(c t).1| ≤ R := by
      dsimp only [c, R]
      have hba2 : |t * (b.2 - a.2)| ≤ |b.2 - a.2| := by
        rw [abs_mul, abs_of_nonneg ht0]; nlinarith [abs_nonneg (b.2 - a.2)]
      have havg : |(a.1 + b.1) / 2| ≤ max |a.1| |a.2| + max |b.1| |b.2| := by
        have := abs_add_le a.1 b.1
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [le_max_left |a.1| |a.2|, le_max_left |b.1| |b.2|, abs_nonneg a.1, abs_nonneg b.1]
      have hsub := abs_sub ((a.1 + b.1) / 2) (t * (b.2 - a.2))
      linarith [abs_nonneg (b.1 - a.1)]
    have h2 : |(c t).2| ≤ R := by
      dsimp only [c, R]
      have hba1 : |t * (b.1 - a.1)| ≤ |b.1 - a.1| := by
        rw [abs_mul, abs_of_nonneg ht0]; nlinarith [abs_nonneg (b.1 - a.1)]
      have havg : |(a.2 + b.2) / 2| ≤ max |a.1| |a.2| + max |b.1| |b.2| := by
        have := abs_add_le a.2 b.2
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [le_max_right |a.1| |a.2|, le_max_right |b.1| |b.2|, abs_nonneg a.2, abs_nonneg b.2]
      have hadd := abs_add_le ((a.2 + b.2) / 2) (t * (b.1 - a.1))
      linarith [abs_nonneg (b.2 - a.2)]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have seg_in_box (p q : Plane) (hp : p ∈ box) (hq : q ∈ box) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ((1 - τ) * p.1 + τ * q.1, (1 - τ) * p.2 + τ * q.2) ∈ box := by
    have hτ0 : 0 ≤ τ := hτ.1
    have hτ1 : 0 ≤ 1 - τ := by linarith [hτ.2]
    exact ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩,
           ⟨by nlinarith [hp.2.1, hq.2.1], by nlinarith [hp.2.2, hq.2.2]⟩⟩
  have ha_box : a ∈ box := by
    have : 0 ≤ max |b.1| |b.2| := le_trans (abs_nonneg _) (le_max_left _ _)
    have : 0 ≤ |b.1 - a.1| + |b.2 - a.2| := by positivity
    exact ⟨⟨by linarith [neg_le_abs a.1, le_max_left |a.1| |a.2|],
            by linarith [le_abs_self a.1, le_max_left |a.1| |a.2|]⟩,
           ⟨by linarith [neg_le_abs a.2, le_max_right |a.1| |a.2|],
            by linarith [le_abs_self a.2, le_max_right |a.1| |a.2|]⟩⟩
  have hb_box : b ∈ box := by
    have : 0 ≤ max |a.1| |a.2| := le_trans (abs_nonneg _) (le_max_left _ _)
    have : 0 ≤ |b.1 - a.1| + |b.2 - a.2| := by positivity
    exact ⟨⟨by linarith [neg_le_abs b.1, le_max_left |b.1| |b.2|],
            by linarith [le_abs_self b.1, le_max_left |b.1| |b.2|]⟩,
           ⟨by linarith [neg_le_abs b.2, le_max_right |b.1| |b.2|],
            by linarith [le_abs_self b.2, le_max_right |b.1| |b.2|]⟩⟩
  obtain ⟨Mc, hMcF, hctMc⟩ := hbox_sub (c t) hct_box
  have hnov1 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ N ∈ F,
      ((1 - τ) * a.1 + τ * (c t).1, (1 - τ) * a.2 + τ * (c t).2) ∉ vertices N := by
    intro τ hτ N hNF hv
    apply htgood
    refine mem_biUnion (Finset.mem_biUnion.mpr ⟨N, hNF, hv⟩) ?_
    exact .inl ⟨τ, hτ, rfl⟩
  have hnov2 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ N ∈ F,
      ((1 - τ) * (c t).1 + τ * b.1, (1 - τ) * (c t).2 + τ * b.2) ∉ vertices N := by
    intro τ hτ N hNF hv
    apply htgood
    refine mem_biUnion (Finset.mem_biUnion.mpr ⟨N, hNF, hv⟩) ?_
    exact .inr ⟨τ, hτ, rfl⟩
  have hMc_cs : Mc.c * Mc.s = 0 :=
    segment_preserves_axis hQ F hFQ
      (fun τ hτ => hbox_sub _ (seg_in_box a (c t) ha_box hct_box τ hτ))
      hnov1 hM₀F hMcF (image_mono hopen_sub_unit ha0) hctMc h0
  exact segment_preserves_axis hQ F hFQ
    (fun τ hτ => hbox_sub _ (seg_in_box (c t) b hct_box hb_box τ hτ))
    hnov2 hMcF hMF hctMc (image_mono hopen_sub_unit hb0) hMc_cs

/-! ### Part 4: Strip-snapping for axis-aligned unit-square tilings -/

private structure CenterTiling (C : Set Plane) : Prop where
  disj : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ |p.1 - q.1| ∨ 1 ≤ |p.2 - q.2|
  cover : ∀ z : Plane, ∃ p ∈ C, |z.1 - p.1| ≤ 1 / 2 ∧ |z.2 - p.2| ≤ 1 / 2
  locfin : ∀ R : ℝ, {p ∈ C | |p.1| ≤ R ∧ |p.2| ≤ R}.Finite

private theorem center_limit {C : Set Plane} (hC : CenterTiling C)
    (seq : ℕ → Plane) (R : ℝ) (hbd : ∀ n, |((seq n).1)| ≤ R ∧ |((seq n).2)| ≤ R) :
    ∃ p ∈ C, ∀ N : ℕ, ∃ n ≥ N, |((seq n).1) - p.1| ≤ 1 / 2 ∧ |((seq n).2) - p.2| ≤ 1 / 2 := by
  classical
  let S := {p ∈ C | |p.1| ≤ R + 1 ∧ |p.2| ≤ R + 1}
  have hSfin : S.Finite := hC.locfin (R + 1)
  let pick (n : ℕ) : Plane := Classical.choose (hC.cover (seq n))
  have hpick_mem (n : ℕ) : pick n ∈ S := by
    have h1 := Classical.choose_spec (hC.cover (seq n))
    refine ⟨h1.1, ?_, ?_⟩
    · have := (abs_sub_abs_le_abs_sub (pick n).1 (seq n).1)
      rw [abs_sub_comm] at this
      linarith [h1.2.1, (hbd n).1]
    · have := (abs_sub_abs_le_abs_sub (pick n).2 (seq n).2)
      rw [abs_sub_comm] at this
      linarith [h1.2.2, (hbd n).2]
  have : Fintype S := hSfin.fintype
  let pick' : ℕ → S := fun n => ⟨pick n, hpick_mem n⟩
  obtain ⟨⟨p, hpS⟩, hinf⟩ := Finite.exists_infinite_fiber pick'
  refine ⟨p, hpS.1, fun N => ?_⟩
  obtain ⟨n, hn, hge⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N
  have hspec := Classical.choose_spec (hC.cover (seq n))
  change pick n ∈ C ∧ |(seq n).1 - (pick n).1| ≤ 1 / 2 ∧ |(seq n).2 - (pick n).2| ≤ 1 / 2 at hspec
  have hpn : pick n = p := congrArg Subtype.val (Set.mem_singleton_iff.mp hn)
  exact ⟨n, hge.le, by simpa [hpn] using hspec.2⟩

private theorem limit_le {a b : ℝ} (h : ∀ N : ℕ, ∃ n ≥ N, a ≤ b + 1 / ((n : ℝ) + 1)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (a - b))
  obtain ⟨n, hn, hle⟩ := h N
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 / ((n : ℝ) + 1) < a - b := by
    rw [div_lt_iff₀ hpos]
    have h2 : 1 / (a - b) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h3 : 1 < ((n : ℝ) + 1) * (a - b) := by
      have hab : 0 < a - b := sub_pos.mpr hlt
      exact (div_lt_iff₀ hab).mp h2
    linarith
  linarith

private theorem limit_ge {a b : ℝ} (h : ∀ N : ℕ, ∃ n ≥ N, b - 1 / ((n : ℝ) + 1) ≤ a) : b ≤ a := by
  have h' : ∀ N : ℕ, ∃ n ≥ N, -a ≤ -b + 1 / ((n : ℝ) + 1) := fun N =>
    let ⟨n, hn, hle⟩ := h N; ⟨n, hn, by linarith⟩
  linarith [limit_le h']

private theorem center_right_of_below {C : Set Plane} (hC : CenterTiling C)
    {x₀ y₀ xq : ℝ} (hp : (x₀, y₀) ∈ C) (hq : (xq, y₀ - 1) ∈ C)
    (hxq1 : x₀ < xq) (hxq2 : xq ≤ x₀ + 1) : (x₀ + 1, y₀) ∈ C := by
  let seq : ℕ → Plane := fun n =>
    (x₀ + 1 / 2 + 1 / (2 * ((n : ℝ) + 1)), y₀ - 1 / 2 + 1 / (2 * ((n : ℝ) + 1)))
  obtain ⟨r, hrC, hinf⟩ := center_limit hC seq (max |x₀| |y₀| + 2) (fun n => by
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    have hle1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    have hpos1 : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by positivity
    exact ⟨by dsimp only [seq]; rw [abs_le]; constructor <;>
                linarith [le_abs_self x₀, neg_le_abs x₀, le_max_left |x₀| |y₀|],
           by dsimp only [seq]; rw [abs_le]; constructor <;>
                linarith [le_abs_self y₀, neg_le_abs y₀, le_max_right |x₀| |y₀|]⟩)
  have hr1_hi : r.1 - 1 / 2 ≤ x₀ + 1 / 2 := limit_le fun N => by
    obtain ⟨n, hn, h1, _⟩ := hinf N
    refine ⟨n, hn, ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := (abs_le.mp h1).1; dsimp only [seq] at this
    have hdiv : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
    linarith
  have hr2_hi : r.2 - 1 / 2 ≤ y₀ - 1 / 2 := limit_le fun N => by
    obtain ⟨n, hn, _, h2⟩ := hinf N
    refine ⟨n, hn, ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := (abs_le.mp h2).1; dsimp only [seq] at this
    have hdiv : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
    linarith
  have hr_gt : x₀ < r.1 ∧ y₀ - 1 < r.2 := by
    obtain ⟨n, _, h1, h2⟩ := hinf 0
    have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have hx := (abs_le.mp h1).2; have hy := (abs_le.mp h2).2
    dsimp only [seq] at hx hy
    exact ⟨by linarith, by linarith⟩
  have hr2_ge : y₀ ≤ r.2 := by
    by_contra hlt; push Not at hlt
    have hne : r ≠ (xq, y₀ - 1) := fun h => by
      have := congrArg Prod.snd h; dsimp at this; linarith
    rcases hC.disj r hrC (xq, y₀ - 1) hq hne with hdx | hdy
    · dsimp at hdx
      rcases le_or_gt 0 (r.1 - xq) with h0 | h0
      · rw [abs_of_nonneg h0] at hdx; linarith
      · rw [abs_of_neg h0] at hdx; linarith
    · dsimp at hdy
      rw [abs_of_pos (by linarith : 0 < r.2 - (y₀ - 1))] at hdy; linarith
  have hr2_eq : r.2 = y₀ := le_antisymm (by linarith) hr2_ge
  have hr1_ne : r ≠ (x₀, y₀) := fun h => by
    have := congrArg Prod.fst h; dsimp at this; linarith
  have hr1_ge : x₀ + 1 ≤ r.1 := by
    rcases hC.disj r hrC (x₀, y₀) hp hr1_ne with hdx | hdy
    · dsimp at hdx
      rw [abs_of_pos (by linarith : 0 < r.1 - x₀)] at hdx; linarith
    · dsimp at hdy; rw [hr2_eq, sub_self, abs_zero] at hdy; norm_num at hdy
  have hr1_eq : r.1 = x₀ + 1 := le_antisymm (by linarith) hr1_ge
  have : r = (x₀ + 1, y₀) := Prod.ext hr1_eq hr2_eq
  rwa [← this]

private theorem reflectX_centerTiling {C : Set Plane} (hC : CenterTiling C) :
    CenterTiling ((fun p : Plane => (-p.1, p.2)) '' C) where
  disj := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun h => hne (by rw [h])
    rcases hC.disj p hp q hq hpq with hx | hy
    · left; dsimp only; rw [show -p.1 - -q.1 = -(p.1 - q.1) by ring, abs_neg]; exact hx
    · right; exact hy
  cover z := by
    obtain ⟨p, hp, hx, hy⟩ := hC.cover (-z.1, z.2)
    refine ⟨(-p.1, p.2), ⟨p, hp, rfl⟩, ?_, hy⟩
    have : z.1 - -p.1 = -(-z.1 - p.1) := by ring
    rw [this, abs_neg]; exact hx
  locfin R := by
    refine ((hC.locfin R).image (fun p : Plane => (-p.1, p.2))).subset ?_
    rintro _ ⟨⟨p, hp, rfl⟩, h1, h2⟩
    exact ⟨p, ⟨hp, by simpa using h1, h2⟩, rfl⟩

private theorem reflectY_centerTiling {C : Set Plane} (hC : CenterTiling C) :
    CenterTiling ((fun p : Plane => (p.1, -p.2)) '' C) where
  disj := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun h => hne (by rw [h])
    rcases hC.disj p hp q hq hpq with hx | hy
    · left; exact hx
    · right; dsimp only; rw [show -p.2 - -q.2 = -(p.2 - q.2) by ring, abs_neg]; exact hy
  cover z := by
    obtain ⟨p, hp, hx, hy⟩ := hC.cover (z.1, -z.2)
    refine ⟨(p.1, -p.2), ⟨p, hp, rfl⟩, hx, ?_⟩
    have : z.2 - -p.2 = -(-z.2 - p.2) := by ring
    rw [this, abs_neg]; exact hy
  locfin R := by
    refine ((hC.locfin R).image (fun p : Plane => (p.1, -p.2))).subset ?_
    rintro _ ⟨⟨p, hp, rfl⟩, h1, h2⟩
    exact ⟨p, ⟨hp, h1, by simpa using h2⟩, rfl⟩

private theorem swap_centerTiling {C : Set Plane} (hC : CenterTiling C) :
    CenterTiling ((fun p : Plane => (p.2, p.1)) '' C) where
  disj := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun h => hne (by rw [h])
    exact (hC.disj p hp q hq hpq).symm
  cover z := by
    obtain ⟨p, hp, hx, hy⟩ := hC.cover (z.2, z.1)
    exact ⟨(p.2, p.1), ⟨p, hp, rfl⟩, hy, hx⟩
  locfin R := by
    refine ((hC.locfin R).image (fun p : Plane => (p.2, p.1))).subset ?_
    rintro _ ⟨⟨p, hp, rfl⟩, h1, h2⟩
    exact ⟨p, ⟨hp, h2, h1⟩, rfl⟩

private theorem center_left_of_below {C : Set Plane} (hC : CenterTiling C)
    {x₀ y₀ xq : ℝ} (hp : (x₀, y₀) ∈ C) (hq : (xq, y₀ - 1) ∈ C)
    (hxq1 : x₀ - 1 ≤ xq) (hxq2 : xq < x₀) : (x₀ - 1, y₀) ∈ C := by
  have h := center_right_of_below (reflectX_centerTiling hC)
    (x₀ := -x₀) (y₀ := y₀) (xq := -xq)
    ⟨(x₀, y₀), hp, rfl⟩ ⟨(xq, y₀ - 1), hq, rfl⟩ (by linarith) (by linarith)
  rcases h with ⟨p, hpC, heq⟩
  have h1 : p = (x₀ - 1, y₀) := by
    have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
    dsimp at hx hy; exact Prod.ext (by linarith) hy
  rwa [← h1]

private theorem center_right_of_above {C : Set Plane} (hC : CenterTiling C)
    {x₀ y₀ xq : ℝ} (hp : (x₀, y₀) ∈ C) (hq : (xq, y₀ + 1) ∈ C)
    (hxq1 : x₀ < xq) (hxq2 : xq ≤ x₀ + 1) : (x₀ + 1, y₀) ∈ C := by
  have h := center_right_of_below (reflectY_centerTiling hC)
    (x₀ := x₀) (y₀ := -y₀) (xq := xq)
    ⟨(x₀, y₀), hp, rfl⟩ ⟨(xq, y₀ + 1), hq, Prod.ext rfl (by ring)⟩ hxq1 hxq2
  rcases h with ⟨p, hpC, heq⟩
  have h1 : p = (x₀ + 1, y₀) := by
    have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
    dsimp at hx hy; exact Prod.ext hx (by linarith)
  rwa [← h1]

private theorem center_left_of_above {C : Set Plane} (hC : CenterTiling C)
    {x₀ y₀ xq : ℝ} (hp : (x₀, y₀) ∈ C) (hq : (xq, y₀ + 1) ∈ C)
    (hxq1 : x₀ - 1 ≤ xq) (hxq2 : xq < x₀) : (x₀ - 1, y₀) ∈ C := by
  have h := center_left_of_below (reflectY_centerTiling hC)
    (x₀ := x₀) (y₀ := -y₀) (xq := xq)
    ⟨(x₀, y₀), hp, rfl⟩ ⟨(xq, y₀ + 1), hq, Prod.ext rfl (by ring)⟩ hxq1 hxq2
  rcases h with ⟨p, hpC, heq⟩
  have h1 : p = (x₀ - 1, y₀) := by
    have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
    dsimp at hx hy; exact Prod.ext hx (by linarith)
  rwa [← h1]

private theorem strip_step_up {C : Set Plane} (hC : CenterTiling C)
    {y₀ α : ℝ} (hrow : ∀ k : ℤ, (α + k, y₀) ∈ C) :
    ∃ β : ℝ, ∀ k : ℤ, (β + k, y₀ + 1) ∈ C := by
  let seq : ℕ → Plane := fun n => (α, y₀ + 1 / 2 + 1 / (2 * ((n : ℝ) + 1)))
  obtain ⟨r, hrC, hinf⟩ := center_limit hC seq (max |α| |y₀| + 2) (fun n => by
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    have hle1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    have hpos1 : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by positivity
    exact ⟨by dsimp only [seq]; linarith [le_max_left |α| |y₀|],
           by dsimp only [seq]; rw [abs_le]; constructor <;>
                linarith [le_abs_self y₀, neg_le_abs y₀, le_max_right |α| |y₀|]⟩)
  have hr2_hi : r.2 - 1 / 2 ≤ y₀ + 1 / 2 := limit_le fun N => by
    obtain ⟨n, hn, _, h2⟩ := hinf N
    refine ⟨n, hn, ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := (abs_le.mp h2).1; dsimp only [seq] at this
    have hdiv : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
    linarith
  have hr2_gt : y₀ < r.2 := by
    obtain ⟨n, _, _, h2⟩ := hinf 0
    have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have := (abs_le.mp h2).2; dsimp only [seq] at this; linarith
  have hr2_ge : y₀ + 1 ≤ r.2 := by
    by_contra hlt; push Not at hlt
    let k : ℤ := ⌊r.1 - α + 1 / 2⌋
    have hxk : |r.1 - (α + k)| ≤ 1 / 2 := by
      rw [abs_le]
      have h1 : (k : ℝ) ≤ r.1 - α + 1 / 2 := Int.floor_le _
      have h2 : r.1 - α + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
      constructor <;> linarith
    have hne : r ≠ (α + k, y₀) := fun heq => by
      have := congrArg Prod.snd heq; dsimp at this; linarith
    rcases hC.disj r hrC (α + k, y₀) (hrow k) hne with hdx | hdy
    · dsimp at hdx; linarith
    · dsimp at hdy; rw [abs_of_pos (by linarith : 0 < r.2 - y₀)] at hdy; linarith
  have hr2_eq : r.2 = y₀ + 1 := le_antisymm (by linarith) hr2_ge
  have hstep_r (x : ℝ) (hx : (x, y₀ + 1) ∈ C) : (x + 1, y₀ + 1) ∈ C := by
    let k : ℤ := ⌊x - α⌋ + 1
    have hk1 : x < α + (k : ℝ) := by
      have := Int.lt_floor_add_one (x - α); dsimp [k]; push_cast; linarith
    have hk2 : α + (k : ℝ) ≤ x + 1 := by
      have := Int.floor_le (x - α); dsimp [k]; push_cast; linarith
    exact center_right_of_below hC hx (by simpa [add_sub_cancel_right] using hrow k) hk1 hk2
  have hstep_l (x : ℝ) (hx : (x, y₀ + 1) ∈ C) : (x - 1, y₀ + 1) ∈ C := by
    let k : ℤ := ⌈x - α⌉ - 1
    have hk1 : x - 1 ≤ α + (k : ℝ) := by
      have := Int.le_ceil (x - α); dsimp [k]; push_cast; linarith
    have hk2 : α + (k : ℝ) < x := by
      have := Int.ceil_lt_add_one (x - α); dsimp [k]; push_cast; linarith
    exact center_left_of_below hC hx (by simpa [add_sub_cancel_right] using hrow k) hk1 hk2
  refine ⟨r.1, fun k => ?_⟩
  induction k using Int.induction_on with
  | zero =>
    have : (r.1 + (0 : ℤ), y₀ + 1) = r := by ext <;> simp [hr2_eq]
    rwa [this]
  | succ m ih =>
    have he : r.1 + ((m + 1 : ℤ) : ℝ) = (r.1 + (m : ℤ)) + 1 := by push_cast; ring
    rw [he]; exact hstep_r _ ih
  | pred m ih =>
    have he : r.1 + ((-(m : ℤ) - 1 : ℤ) : ℝ) = (r.1 + (-(m : ℤ) : ℤ)) - 1 := by push_cast; ring
    rw [he]; exact hstep_l _ ih

private theorem strip_step_down {C : Set Plane} (hC : CenterTiling C)
    {y₀ α : ℝ} (hrow : ∀ k : ℤ, (α + k, y₀) ∈ C) :
    ∃ β : ℝ, ∀ k : ℤ, (β + k, y₀ - 1) ∈ C := by
  obtain ⟨β, hβ⟩ := strip_step_up (reflectY_centerTiling hC) (y₀ := -y₀) (α := α)
    (fun k => ⟨(α + k, y₀), hrow k, rfl⟩)
  refine ⟨β, fun k => ?_⟩
  obtain ⟨p, hpC, heq⟩ := hβ k
  have hp : p = (β + k, y₀ - 1) := by
    have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
    dsimp at hx hy; exact Prod.ext hx (by linarith)
  rwa [← hp]

private theorem horizontal_strips_of_row {C : Set Plane} (hC : CenterTiling C)
    {y₀ α₀ : ℝ} (hrow : ∀ k : ℤ, (α₀ + k, y₀) ∈ C) :
    ∃ (α : ℤ → ℝ), (∀ j, 0 ≤ α j ∧ α j < 1) ∧
      C = {p : Plane | ∃ i j : ℤ, p = (α j + i, y₀ + j)} := by
  classical
  have hall : ∀ j : ℤ, ∃ β : ℝ, ∀ k : ℤ, (β + k, y₀ + j) ∈ C := by
    intro j
    induction j using Int.induction_on with
    | zero => exact ⟨α₀, fun k => by simpa using hrow k⟩
    | succ m ih =>
      obtain ⟨β, hβ⟩ := ih
      obtain ⟨γ, hγ⟩ := strip_step_up hC hβ
      refine ⟨γ, fun k => ?_⟩
      have : y₀ + ((m : ℤ) + 1 : ℤ) = y₀ + (m : ℤ) + 1 := by push_cast; ring
      rw [this]; exact hγ k
    | pred m ih =>
      obtain ⟨β, hβ⟩ := ih
      obtain ⟨γ, hγ⟩ := strip_step_down hC hβ
      refine ⟨γ, fun k => ?_⟩
      have : y₀ + ((-(m : ℤ) - 1 : ℤ) : ℝ) = y₀ + (-(m : ℤ) : ℤ) - 1 := by push_cast; ring
      rw [this]; exact hγ k
  let β : ℤ → ℝ := fun j => Classical.choose (hall j)
  have hβ : ∀ j k : ℤ, (β j + k, y₀ + j) ∈ C := fun j => Classical.choose_spec (hall j)
  let α : ℤ → ℝ := fun j => β j - ⌊β j⌋
  have hα_range (j : ℤ) : 0 ≤ α j ∧ α j < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hα_mem (i j : ℤ) : (α j + i, y₀ + j) ∈ C := by
    have : α j + (i : ℝ) = β j + ((i - ⌊β j⌋ : ℤ) : ℝ) := by
      dsimp only [α]; rw [Int.cast_sub]; ring
    rw [this]; exact hβ j (i - ⌊β j⌋)
  refine ⟨α, hα_range, ?_⟩
  ext p
  constructor
  · intro hpC
    let j : ℤ := ⌊p.2 - y₀ + 1 / 2⌋
    have hj_near : |p.2 - (y₀ + j)| ≤ 1 / 2 := by
      rw [abs_le]
      have h1 : (j : ℝ) ≤ p.2 - y₀ + 1 / 2 := Int.floor_le _
      have h2 : p.2 - y₀ + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
      constructor <;> linarith
    let i : ℤ := ⌊p.1 - α j + 1 / 2⌋
    have hi_near : |p.1 - (α j + i)| ≤ 1 / 2 := by
      rw [abs_le]
      have h1 : (i : ℝ) ≤ p.1 - α j + 1 / 2 := Int.floor_le _
      have h2 : p.1 - α j + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
      constructor <;> linarith
    have heq : p = (α j + i, y₀ + j) := by
      by_contra hne
      rcases hC.disj p hpC (α j + i, y₀ + j) (hα_mem i j) hne with hdx | hdy
      · dsimp at hdx; linarith
      · dsimp at hdy; linarith
    exact ⟨i, j, heq⟩
  · rintro ⟨i, j, rfl⟩
    exact hα_mem i j

private theorem horizontal_strips_of_misaligned {C : Set Plane} (hC : CenterTiling C)
    {x₁ y₁ x₂ : ℝ} (h1 : (x₁, y₁) ∈ C) (h2 : (x₂, y₁ + 1) ∈ C)
    (hlt1 : x₁ < x₂) (hlt2 : x₂ < x₁ + 1) :
    ∃ (α : ℤ → ℝ), (∀ j, 0 ≤ α j ∧ α j < 1) ∧
      C = {p : Plane | ∃ i j : ℤ, p = (α j + i, y₁ + j)} := by
  have hpair : ∀ k : ℤ, (x₁ + k, y₁) ∈ C ∧ (x₂ + k, y₁ + 1) ∈ C := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using And.intro h1 h2
    | succ m ih =>
      have h1' : (x₁ + ((m : ℤ) + 1 : ℤ), y₁) ∈ C := by
        have he : x₁ + ((m : ℤ) + 1 : ℤ) = (x₁ + (m : ℤ)) + 1 := by push_cast; ring
        rw [he]
        exact center_right_of_above hC ih.1 ih.2 (by linarith) (by linarith)
      have h2' : (x₂ + ((m : ℤ) + 1 : ℤ), y₁ + 1) ∈ C := by
        have he : x₂ + ((m : ℤ) + 1 : ℤ) = (x₂ + (m : ℤ)) + 1 := by push_cast; ring
        rw [he]
        have h1'' : (x₁ + (m : ℤ) + 1, y₁ + 1 - 1) ∈ C := by
          have : (x₁ + ((m : ℤ) + 1 : ℤ), y₁) = (x₁ + (m : ℤ) + 1, y₁ + 1 - 1) := by
            ext <;> [push_cast; skip] <;> ring
          rwa [← this]
        exact center_right_of_below hC ih.2 h1'' (by linarith) (by linarith)
      exact ⟨h1', h2'⟩
    | pred m ih =>
      have h2' : (x₂ + (-(m : ℤ) - 1 : ℤ), y₁ + 1) ∈ C := by
        have he : x₂ + ((-(m : ℤ) - 1 : ℤ) : ℝ) = (x₂ + (-(m : ℤ) : ℤ)) - 1 := by push_cast; ring
        rw [he]
        exact center_left_of_below hC ih.2 (by simpa [add_sub_cancel_right] using ih.1)
          (by push_cast; linarith) (by push_cast; linarith)
      have h1' : (x₁ + (-(m : ℤ) - 1 : ℤ), y₁) ∈ C := by
        have he : x₁ + ((-(m : ℤ) - 1 : ℤ) : ℝ) = (x₁ + (-(m : ℤ) : ℤ)) - 1 := by push_cast; ring
        rw [he]
        have h2'' : (x₂ + (-(m : ℤ) : ℤ) - 1, y₁ + 1) ∈ C := by
          have : (x₂ + (-(m : ℤ) - 1 : ℤ), y₁ + 1) = (x₂ + (-(m : ℤ) : ℤ) - 1, y₁ + 1) := by
            ext <;> [push_cast; skip] <;> ring
          rwa [← this]
        exact center_left_of_above hC ih.1 h2'' (by push_cast; linarith) (by push_cast; linarith)
      exact ⟨h1', h2'⟩
  exact horizontal_strips_of_row hC (fun k => (hpair k).1)

private theorem vertical_strips_of_misaligned {C : Set Plane} (hC : CenterTiling C)
    {x₁ y₁ y₂ : ℝ} (h1 : (x₁, y₁) ∈ C) (h2 : (x₁ + 1, y₂) ∈ C)
    (hne : y₁ ≠ y₂) (hclose : |y₂ - y₁| < 1) :
    ∃ (β : ℤ → ℝ), (∀ i, 0 ≤ β i ∧ β i < 1) ∧
      C = {p : Plane | ∃ i j : ℤ, p = (x₁ + i, β i + j)} := by
  have hS : CenterTiling ((fun q : Plane => (q.2, q.1)) '' C) := swap_centerTiling hC
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt2 : y₂ < y₁ + 1 := by rw [abs_of_pos (sub_pos.mpr hlt)] at hclose; linarith
    obtain ⟨β, hβ, hSeq⟩ := horizontal_strips_of_misaligned hS
      ⟨(x₁, y₁), h1, rfl⟩ ⟨(x₁ + 1, y₂), h2, rfl⟩ hlt hlt2
    refine ⟨β, hβ, ?_⟩
    ext p
    have hp : (p.2, p.1) ∈ (fun q : Plane => (q.2, q.1)) '' C ↔ p ∈ C := by
      constructor
      · rintro ⟨q, hq, heq⟩
        have : q = p := Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        rwa [← this]
      · intro hpC; exact ⟨p, hpC, rfl⟩
    rw [← hp, hSeq]
    constructor
    · rintro ⟨j, i, heq⟩; exact ⟨i, j, Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)⟩
    · rintro ⟨i, j, rfl⟩; exact ⟨j, i, rfl⟩
  · have hlt2 : y₁ < y₂ + 1 := by rw [abs_of_neg (sub_neg.mpr hgt)] at hclose; linarith
    let C' := (fun q : Plane => (-q.1, q.2)) '' ((fun q : Plane => (q.2, q.1)) '' C)
    have hC' : CenterTiling C' := reflectX_centerTiling hS
    obtain ⟨γ, hγ, hC'eq⟩ := horizontal_strips_of_misaligned hC'
      ⟨(y₁, x₁), ⟨(x₁, y₁), h1, rfl⟩, rfl⟩
      ⟨(y₂, x₁ + 1), ⟨(x₁ + 1, y₂), h2, rfl⟩, rfl⟩
      (by linarith) (by linarith)
    let β : ℤ → ℝ := fun i => -γ i - ⌊-γ i⌋
    have hβ (i : ℤ) : 0 ≤ β i ∧ β i < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    refine ⟨β, hβ, ?_⟩
    ext p
    have hp : (-p.2, p.1) ∈ C' ↔ p ∈ C := by
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, heq⟩
        have h1' := congrArg Prod.fst heq; have h2' := congrArg Prod.snd heq
        dsimp at h1' h2'
        have : q = p := Prod.ext h2' (by linarith)
        rwa [← this]
      · intro hpC; exact ⟨(p.2, p.1), ⟨p, hpC, rfl⟩, rfl⟩
    rw [← hp, hC'eq]
    constructor
    · rintro ⟨j, i, heq⟩
      have h1' := congrArg Prod.fst heq; have h2' := congrArg Prod.snd heq
      dsimp at h1' h2'
      refine ⟨i, -j + ⌊-γ i⌋, Prod.ext h2' ?_⟩
      dsimp only [β]
      rw [Int.cast_add, Int.cast_neg]
      linarith
    · rintro ⟨i, j, rfl⟩
      refine ⟨-j + ⌊-γ i⌋, i, Prod.ext ?_ rfl⟩
      dsimp only [β]
      rw [Int.cast_add, Int.cast_neg]
      ring

private theorem centerTiling_strips {C : Set Plane} (hC : CenterTiling C) :
    (∃ y₀ : ℝ, ∃ α : ℤ → ℝ, (∀ j, 0 ≤ α j ∧ α j < 1) ∧
      C = {p : Plane | ∃ i j : ℤ, p = (α j + i, y₀ + j)}) ∨
    (∃ x₀ : ℝ, ∃ β : ℤ → ℝ, (∀ i, 0 ≤ β i ∧ β i < 1) ∧
      C = {p : Plane | ∃ i j : ℤ, p = (x₀ + i, β i + j)}) := by
  by_cases hV : ∃ x₁ y₁ y₂ : ℝ, (x₁, y₁) ∈ C ∧ (x₁ + 1, y₂) ∈ C ∧ y₁ ≠ y₂ ∧ |y₂ - y₁| < 1
  · rcases hV with ⟨x₁, y₁, y₂, h1, h2, hne, hclose⟩
    obtain ⟨β, hβ, hCeq⟩ := vertical_strips_of_misaligned hC h1 h2 hne hclose
    exact .inr ⟨x₁, β, hβ, hCeq⟩
  obtain ⟨p₀, hp₀, _, _⟩ := hC.cover (0, 0)
  have hstep_r (D : Set Plane) (hD : CenterTiling D)
      (hnoV : ¬ ∃ x₁ y₁ y₂ : ℝ, (x₁, y₁) ∈ D ∧ (x₁ + 1, y₂) ∈ D ∧ y₁ ≠ y₂ ∧ |y₂ - y₁| < 1)
      (x y : ℝ) (hxy : (x, y) ∈ D) : (x + 1, y) ∈ D := by
    let seq : ℕ → Plane := fun n => (x + 1 / 2 + 1 / (2 * ((n : ℝ) + 1)), y)
    obtain ⟨r, hrD, hinf⟩ := center_limit hD seq (max |x| |y| + 2) (fun n => by
      have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have hle1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
      have hpos1 : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by positivity
      exact ⟨by dsimp only [seq]; rw [abs_le]; constructor <;>
                  linarith [le_abs_self x, neg_le_abs x, le_max_left |x| |y|],
             by dsimp only [seq]; linarith [le_max_right |x| |y|]⟩)
    have hr1_hi : r.1 - 1 / 2 ≤ x + 1 / 2 := limit_le fun N => by
      obtain ⟨n, hn, h1, _⟩ := hinf N
      refine ⟨n, hn, ?_⟩
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := (abs_le.mp h1).1; dsimp only [seq] at this
      have hdiv : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) hpos]; linarith
      linarith
    have hr1_gt : x < r.1 := by
      obtain ⟨n, _, h1, _⟩ := hinf 0
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have := (abs_le.mp h1).2; dsimp only [seq] at this; linarith
    have hr2_near : |y - r.2| ≤ 1 / 2 := by
      obtain ⟨n, _, _, h2⟩ := hinf 0; simpa [seq] using h2
    have hne : r ≠ (x, y) := fun h => by
      have := congrArg Prod.fst h; dsimp at this; linarith
    have hr1_ge : x + 1 ≤ r.1 := by
      rcases hD.disj r hrD (x, y) hxy hne with hdx | hdy
      · dsimp at hdx; rw [abs_of_pos (by linarith : 0 < r.1 - x)] at hdx; linarith
      · dsimp at hdy; rw [abs_sub_comm] at hdy; linarith
    have hr1_eq : r.1 = x + 1 := le_antisymm (by linarith) hr1_ge
    have hr2_eq : r.2 = y := by
      by_contra hney
      apply hnoV
      refine ⟨x, y, r.2, hxy, ?_, Ne.symm hney, ?_⟩
      · rwa [← hr1_eq]
      · rw [abs_sub_comm]; linarith
    have : r = (x + 1, y) := Prod.ext hr1_eq hr2_eq
    rwa [← this]
  have hnoV_ref : ¬ ∃ x₁ y₁ y₂ : ℝ, (x₁, y₁) ∈ (fun p : Plane => (-p.1, p.2)) '' C ∧
      (x₁ + 1, y₂) ∈ (fun p : Plane => (-p.1, p.2)) '' C ∧ y₁ ≠ y₂ ∧ |y₂ - y₁| < 1 := by
    rintro ⟨x₁, y₁, y₂, ⟨p, hpC, hp⟩, ⟨q, hqC, hq⟩, hne, hcl⟩
    apply hV
    have hp1 : p = (-x₁, y₁) := Prod.ext (by have := congrArg Prod.fst hp; dsimp at this; linarith)
      (by have := congrArg Prod.snd hp; exact this)
    have hq1 : q = (-x₁ - 1, y₂) := Prod.ext (by have := congrArg Prod.fst hq; dsimp at this; linarith)
      (by have := congrArg Prod.snd hq; exact this)
    refine ⟨-x₁ - 1, y₂, y₁, hq1 ▸ hqC, ?_, hne.symm, by rwa [abs_sub_comm]⟩
    have : (-x₁ - 1 + 1, y₁) = p := by rw [hp1]; ext <;> ring
    rwa [this]
  have hstep_l (x y : ℝ) (hxy : (x, y) ∈ C) : (x - 1, y) ∈ C := by
    have h := hstep_r _ (reflectX_centerTiling hC) hnoV_ref (-x) y ⟨(x, y), hxy, rfl⟩
    rcases h with ⟨p, hpC, hp⟩
    have : p = (x - 1, y) := Prod.ext (by have := congrArg Prod.fst hp; dsimp at this; linarith)
      (by have := congrArg Prod.snd hp; exact this)
    rwa [← this]
  have hrow : ∀ k : ℤ, (p₀.1 + k, p₀.2) ∈ C := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using hp₀
    | succ m ih =>
      have he : p₀.1 + ((m : ℤ) + 1 : ℤ) = (p₀.1 + (m : ℤ)) + 1 := by push_cast; ring
      rw [he]; exact hstep_r C hC hV _ _ ih
    | pred m ih =>
      have he : p₀.1 + ((-(m : ℤ) - 1 : ℤ) : ℝ) = (p₀.1 + (-(m : ℤ) : ℤ)) - 1 := by push_cast; ring
      rw [he]; exact hstep_l _ _ ih
  obtain ⟨α, hα, hCeq⟩ := horizontal_strips_of_row hC hrow
  exact .inl ⟨p₀.2, α, hα, hCeq⟩

/-! ### Part 5: Grid-snapping equivalence and Euclidean co-RE membership -/

def TranslationInvariantM (allowed : Set Motion) : Prop :=
  ∀ M ∈ allowed, ∀ x y : ℝ, (shiftMotion x y).comp M ∈ allowed

noncomputable def orientSet (allowed : Set Motion) (R : Motion) : Finset (Fin 8) :=
  letI := Classical.decPred (· ∈ allowed)
  Finset.univ.filter fun k => R.inv.comp (d4Motion k) ∈ allowed

noncomputable def orientFamily (allowed : Set Motion) : Finset (Finset (Fin 8)) :=
  letI := Classical.decPred fun H : Finset (Fin 8) =>
    ∃ R : Motion, R.d = 1 ∧ R.a = 0 ∧ R.b = 0 ∧ H = orientSet allowed R
  Finset.univ.filter fun H =>
    ∃ R : Motion, R.d = 1 ∧ R.a = 0 ∧ R.b = 0 ∧ H = orientSet allowed R

private theorem motion_comp_shift_lin (M : Motion) (x y : ℝ) :
    (M.comp (shiftMotion x y)).c = M.c ∧
    (M.comp (shiftMotion x y)).s = M.s ∧
    (M.comp (shiftMotion x y)).d = M.d := by
  simp [Motion.comp, shiftMotion]

private theorem motion_comp_shift_ab (M : Motion) (x y : ℝ) :
    ((M.comp (shiftMotion x y)).a, (M.comp (shiftMotion x y)).b) = M.act (x, y) := by
  simp [Motion.comp, shiftMotion]

private theorem d4_act_add (M : Motion) (k : Fin 8)
    (hc : M.c = (d4Motion k).c) (hs : M.s = (d4Motion k).s) (hd : M.d = (d4Motion k).d)
    (p : Cell) :
    M.act (pt p) = (M.a + ((dihedral k.val p).1 : ℝ), M.b + ((dihedral k.val p).2 : ℝ)) := by
  have h1 := d4Motion_act_pt k p
  have h2 : M.act (pt p) = (M.a + ((d4Motion k).act (pt p)).1, M.b + ((d4Motion k).act (pt p)).2) := by
    have ha : (d4Motion k).a = 0 := rfl
    have hb : (d4Motion k).b = 0 := rfl
    ext <;> (simp only [Motion.act, hc, hs, hd, ha, hb, zero_add]; try ring)
  rw [h2, h1]; rfl

private theorem motion_comp_d4_lin (R M : Motion) (k : Fin 8)
    (hc : (R.comp M).c = (d4Motion k).c) (hs : (R.comp M).s = (d4Motion k).s)
    (hd : (R.comp M).d = (d4Motion k).d) :
    (R.inv.comp (d4Motion k)).c = M.c ∧
    (R.inv.comp (d4Motion k)).s = M.s ∧
    (R.inv.comp (d4Motion k)).d = M.d := by
  have haux (A B : Motion) (hc' : A.c = B.c) (hs' : A.s = B.s) (hd' : A.d = B.d) :
      (R.inv.comp A).c = (R.inv.comp B).c ∧
      (R.inv.comp A).s = (R.inv.comp B).s ∧
      (R.inv.comp A).d = (R.inv.comp B).d := by
    simp [Motion.comp, hc', hs', hd']
  have h1 := haux (d4Motion k) (R.comp M) hc.symm hs.symm hd.symm
  have hact (z : Plane) : (R.inv.comp (R.comp M)).act z = M.act z := by
    rw [Motion.comp_act, Motion.comp_act, R.undo]
  have h0 := hact (0, 0)
  have h10 := hact (1, 0)
  have h01 := hact (0, 1)
  simp only [Motion.act, Prod.mk.injEq, mul_zero, mul_one, sub_zero, zero_sub, add_zero] at h0 h10 h01
  have hc' : (R.inv.comp (R.comp M)).c = M.c := by linarith
  have hs' : (R.inv.comp (R.comp M)).s = M.s := by linarith
  have hd' : (R.inv.comp (R.comp M)).d = M.d := by
    rw [hc', hs'] at h10 h01
    rcases (R.inv.comp (R.comp M)).sign with h | h <;> rcases M.sign with hm | hm
    · rw [h, hm]
    · exfalso
      have h1' : ((R.inv.comp (R.comp M)).d : ℝ) * M.c = (M.d : ℝ) * M.c := by linarith [h0.1, h10.1]
      have h2' : ((R.inv.comp (R.comp M)).d : ℝ) * M.s = (M.d : ℝ) * M.s := by linarith [h0.1, h01.1]
      rw [h, hm] at h1' h2'; norm_num at h1' h2'; nlinarith [M.norm]
    · exfalso
      have h1' : ((R.inv.comp (R.comp M)).d : ℝ) * M.c = (M.d : ℝ) * M.c := by linarith [h0.1, h10.1]
      have h2' : ((R.inv.comp (R.comp M)).d : ℝ) * M.s = (M.d : ℝ) * M.s := by linarith [h0.1, h01.1]
      rw [h, hm] at h1' h2'; norm_num at h1' h2'; nlinarith [M.norm]
    · rw [h, hm]
  exact ⟨h1.1.trans hc', h1.2.1.trans hs', h1.2.2.trans hd'⟩

theorem gridSnap_iff {allowed : Set Motion} (hT : TranslationInvariantM allowed) (s : Shape) :
    (∃ P ⊆ allowed, ∀ᵐ z : Plane, ∃! M ∈ P, z ∈ M.home '' solid s) ↔
      ∃ H ∈ orientFamily allowed, TilesWith H s := by
  classical
  constructor
  · rintro ⟨P, hPsub, hae⟩
    have hne_ae : ∃ z : Plane, ∃! M ∈ P, z ∈ M.home '' solid s := by
      by_contra hnone
      push Not at hnone
      have h0 : volume (univ : Set Plane) = 0 :=
        measure_mono_null (fun z _ => hnone z) (ae_iff.mp hae)
      have hpos : (0 : ENNReal) < volume (univ : Set Plane) :=
        isOpen_univ.measure_pos volume univ_nonempty
      exact hpos.ne' h0
    obtain ⟨z₀, M₀, ⟨hM₀P, y₀, hy₀s, _⟩, _⟩ := hne_ae
    obtain ⟨p₀, hp₀s, _, _⟩ := hy₀s
    let R₀ : Motion := alignRot M₀
    have hR₀d : R₀.d = 1 := rfl
    have hR₀a : R₀.a = 0 := rfl
    have hR₀b : R₀.b = 0 := rfl
    let P' : Set Motion := (R₀.comp ·) '' P
    have hae' : ∀ᵐ z : Plane, ∃! M' ∈ P', z ∈ M'.home '' solid s := by
      have hmp := (motion_measurePreserving R₀.inv).quasiMeasurePreserving.ae hae
      filter_upwards [hmp] with z hz
      obtain ⟨M, ⟨hMP, hMz⟩, hu⟩ := hz
      refine ⟨R₀.comp M, ⟨⟨M, hMP, rfl⟩, ?_⟩, ?_⟩
      · obtain ⟨w, hw, hwe⟩ := hMz
        refine ⟨w, hw, ?_⟩
        rw [home_apply, Motion.comp_act]
        rw [home_apply, home_apply] at hwe
        rw [hwe, R₀.redo]
      · rintro _ ⟨⟨M₁, hM₁P, rfl⟩, w, hw, hwe⟩
        have hM₁z : R₀.inv.home z ∈ M₁.home '' solid s := by
          refine ⟨w, hw, ?_⟩
          rw [home_apply, home_apply]
          rw [home_apply, Motion.comp_act] at hwe
          rw [← hwe, R₀.undo]
        exact congrArg (R₀.comp ·) (hu M₁ ⟨hM₁P, hM₁z⟩)
    -- Build the unit-square tiling Q = {M'.comp (shiftMotion p.1 p.2) | M' ∈ P', p ∈ s}.
    let sh (p : Cell) : Motion := shiftMotion (p.1 : ℝ) (p.2 : ℝ)
    let Q : Set Motion := {N | ∃ M' ∈ P', ∃ p ∈ s, N = M'.comp (sh p)}
    have hQ : SqTiling Q := by
      refine ⟨?_, ?_⟩
      · rintro N₁ ⟨M₁, hM₁, p₁, hp₁, rfl⟩ N₂ ⟨M₂, hM₂, p₂, hp₂, rfl⟩ hne
        rw [Set.disjoint_iff]
        rintro z ⟨hz1, hz2⟩
        let U := (M₁.comp (sh p₁)).home '' openUnitSq ∩
                 (M₂.comp (sh p₂)).home '' openUnitSq
        have hUopen : IsOpen U :=
          ((M₁.comp (sh p₁)).home.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).inter
          ((M₂.comp (sh p₂)).home.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
        have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨z, hz1, hz2⟩
        have hUgood : ∃ w ∈ U, ∃! M' ∈ P', w ∈ M'.home '' solid s := by
          by_contra hbad
          push Not at hbad
          have hsub : U ⊆ {w | ¬ ∃! M' ∈ P', w ∈ M'.home '' solid s} := fun w hw => hbad w hw
          have hzero : volume U = 0 := measure_mono_null hsub (ae_iff.mp hae')
          exact hUpos.ne' hzero
        obtain ⟨w, ⟨hw1, hw2⟩, huniq⟩ := hUgood
        have sub_solid (M' : Motion) (p : Cell) (hp : p ∈ s) :
            (M'.comp (sh p)).home '' openUnitSq ⊆ M'.home '' solid s := by
          rintro x ⟨u, hu, rfl⟩
          refine ⟨(sh p).act u, ?_, (M'.comp_act (sh p) u).symm⟩
          rw [solid_eq_iUnion_unitSq]
          refine mem_biUnion hp ⟨u, ⟨⟨hu.1.1.le, hu.1.2.le⟩, ⟨hu.2.1.le, hu.2.2.le⟩⟩, rfl⟩
        have hM12 : M₁ = M₂ := huniq.unique ⟨hM₁, sub_solid M₁ p₁ hp₁ hw1⟩ ⟨hM₂, sub_solid M₂ p₂ hp₂ hw2⟩
        subst hM12
        obtain ⟨u₁, hu₁, he₁⟩ := hw1
        obtain ⟨u₂, hu₂, he₂⟩ := hw2
        have hact_eq : (sh p₁).act u₁ = (sh p₂).act u₂ := by
          have h1 : M₁.act ((sh p₁).act u₁) = M₁.act ((sh p₂).act u₂) := by
            rw [← Motion.comp_act, ← Motion.comp_act]
            exact he₁.trans he₂.symm
          have h2 := congrArg M₁.inv.act h1
          rwa [M₁.undo, M₁.undo] at h2
        have hp12 : p₁ = p₂ := by
          have hnear1 : |((sh p₁).act u₁).1 - p₁.1| < 1 / 2 ∧
              |((sh p₁).act u₁).2 - p₁.2| < 1 / 2 := by
            rw [shift_act_pt]
            exact ⟨abs_lt.mpr (by dsimp; constructor <;> linarith [hu₁.1.1, hu₁.1.2]),
                   abs_lt.mpr (by dsimp; constructor <;> linarith [hu₁.2.1, hu₁.2.2])⟩
          have hnear2 : Near ((sh p₁).act u₁) (pt p₂) := by
            rw [hact_eq, shift_act_pt]
            exact ⟨abs_le.mpr (by dsimp [pt]; constructor <;> linarith [hu₂.1.1, hu₂.1.2]),
                   abs_le.mpr (by dsimp [pt]; constructor <;> linarith [hu₂.2.1, hu₂.2.2])⟩
          exact near_unique hnear1 hnear2
        exact hne (by rw [hp12])
      · filter_upwards [hae'] with z hz
        obtain ⟨M', ⟨hM', y, hy, rfl⟩, _⟩ := hz
        rw [solid_eq_iUnion_unitSq] at hy
        simp only [mem_iUnion] at hy
        obtain ⟨p, hp, u, hu, rfl⟩ := hy
        exact ⟨M'.comp (sh p), ⟨M', hM', p, hp, rfl⟩, u, hu, M'.comp_act (sh p) u⟩
    -- Every square in Q (hence every M' ∈ P') is axis-aligned!
    have hN₀Q : (R₀.comp M₀).comp (sh p₀) ∈ Q := ⟨R₀.comp M₀, ⟨M₀, hM₀P, rfl⟩, p₀, hp₀s, rfl⟩
    have hN₀_cs : ((R₀.comp M₀).comp (sh p₀)).c * ((R₀.comp M₀).comp (sh p₀)).s = 0 := by
      have hlin := motion_comp_shift_lin (R₀.comp M₀) p₀.1 p₀.2
      have hal := alignRot_comp_aligned M₀
      rw [hlin.1, hlin.2.1, hal.2, mul_zero]
    have hQ_axis : ∀ N ∈ Q, N.c * N.s = 0 := sqTiling_all_axis hQ hN₀Q hN₀_cs
    have hP'_axis : ∀ M' ∈ P', M'.c * M'.s = 0 := by
      intro M' hM'
      have hlin := motion_comp_shift_lin M' p₀.1 p₀.2
      have := hQ_axis (M'.comp (sh p₀)) ⟨M', hM', p₀, hp₀s, rfl⟩
      rwa [hlin.1, hlin.2.1] at this
    -- The centers C = {(N.a, N.b) | N ∈ Q} form a CenterTiling!
    let C : Set Plane := (fun N : Motion => (N.a, N.b)) '' Q
    have hC : CenterTiling C := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨N₁, hN₁, rfl⟩ _ ⟨N₂, hN₂, rfl⟩ hne
        have hNne : N₁ ≠ N₂ := fun h => hne (by rw [h])
        have hd := hQ.disj N₁ hN₁ N₂ hN₂ hNne
        rw [(axis_image_unitSq N₁ (hQ_axis N₁ hN₁)).2,
            (axis_image_unitSq N₂ (hQ_axis N₂ hN₂)).2] at hd
        by_contra hnot; push Not at hnot
        let m : Plane := ((N₁.a + N₂.a) / 2, (N₁.b + N₂.b) / 2)
        have h1 := abs_lt.mp hnot.1
        have h2 := abs_lt.mp hnot.2
        have hm1 : m ∈ Ioo (N₁.a - 1 / 2) (N₁.a + 1 / 2) ×ˢ Ioo (N₁.b - 1 / 2) (N₁.b + 1 / 2) :=
          ⟨⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩,
           ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩⟩
        have hm2 : m ∈ Ioo (N₂.a - 1 / 2) (N₂.a + 1 / 2) ×ˢ Ioo (N₂.b - 1 / 2) (N₂.b + 1 / 2) :=
          ⟨⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩,
           ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩⟩
        exact disjoint_left.mp hd hm1 hm2
      · intro z
        obtain ⟨N, hNQ, hzN⟩ := sqTiling_full_cover hQ z
        rw [(axis_image_unitSq N (hQ_axis N hNQ)).1] at hzN
        refine ⟨(N.a, N.b), ⟨N, hNQ, rfl⟩,
          abs_le.mpr ⟨by linarith [hzN.1.1], by linarith [hzN.1.2]⟩,
          abs_le.mpr ⟨by linarith [hzN.2.1], by linarith [hzN.2.2]⟩⟩
      · intro R
        have hfin := sqTiling_local_finite hQ (max R 0 + 1)
        refine (hfin.image (fun N : Motion => (N.a, N.b))).subset ?_
        rintro _ ⟨⟨N, hNQ, rfl⟩, h1, h2⟩
        refine ⟨N, ⟨hNQ, (N.a, N.b), ?_, ?_⟩, rfl⟩
        · rw [(axis_image_unitSq N (hQ_axis N hNQ)).1]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · have h1' := abs_le.mp h1
          have h2' := abs_le.mp h2
          have hR := le_max_left R 0
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    -- Helper: unique center correspondence between Q and C.
    have hcenter_inj : ∀ N₁ ∈ Q, ∀ N₂ ∈ Q, (N₁.a, N₁.b) = (N₂.a, N₂.b) → N₁ = N₂ := by
      intro N₁ hN₁ N₂ hN₂ heq
      by_contra hne
      have hd := hQ.disj N₁ hN₁ N₂ hN₂ hne
      rw [(axis_image_unitSq N₁ (hQ_axis N₁ hN₁)).2,
          (axis_image_unitSq N₂ (hQ_axis N₂ hN₂)).2] at hd
      have h1 : (N₁.a, N₁.b) ∈ Ioo (N₁.a - 1 / 2) (N₁.a + 1 / 2) ×ˢ Ioo (N₁.b - 1 / 2) (N₁.b + 1 / 2) :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have h2 : (N₁.a, N₁.b) ∈ Ioo (N₂.a - 1 / 2) (N₂.a + 1 / 2) ×ˢ Ioo (N₂.b - 1 / 2) (N₂.b + 1 / 2) := by
        rw [heq]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      exact disjoint_left.mp hd h1 h2
    have hpair_inj : ∀ M₁ ∈ P', ∀ p₁ ∈ s, ∀ M₂ ∈ P', ∀ p₂ ∈ s,
        M₁.act (pt p₁) = M₂.act (pt p₂) → M₁ = M₂ ∧ p₁ = p₂ := by
      intro M₁ hM₁ p₁ hp₁ M₂ hM₂ p₂ hp₂ heq
      have hNeq : M₁.comp (sh p₁) = M₂.comp (sh p₂) :=
        hcenter_inj _ ⟨M₁, hM₁, p₁, hp₁, rfl⟩ _ ⟨M₂, hM₂, p₂, hp₂, rfl⟩
          (by rw [motion_comp_shift_ab, motion_comp_shift_ab]; exact heq)
      have hsub (M' : Motion) (p : Cell) (hp : p ∈ s) :
          (M'.comp (sh p)).home '' openUnitSq ⊆ M'.home '' solid s := by
        rintro x ⟨u, hu, rfl⟩
        refine ⟨(sh p).act u, ?_, (M'.comp_act (sh p) u).symm⟩
        rw [solid_eq_iUnion_unitSq]
        exact mem_biUnion hp ⟨u, ⟨⟨hu.1.1.le, hu.1.2.le⟩, ⟨hu.2.1.le, hu.2.2.le⟩⟩, rfl⟩
      let U := (M₁.comp (sh p₁)).home '' openUnitSq
      have hUopen : IsOpen U := (M₁.comp (sh p₁)).home.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
      have hUpos : 0 < volume U := hUopen.measure_pos volume
        ⟨(M₁.comp (sh p₁)).act (0, 0), (0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
      have hUgood : ∃ w ∈ U, ∃! M' ∈ P', w ∈ M'.home '' solid s := by
        by_contra hbad; push Not at hbad
        exact hUpos.ne' (measure_mono_null (fun w hw => hbad w hw) (ae_iff.mp hae'))
      obtain ⟨w, hw, huniq⟩ := hUgood
      have hM12 : M₁ = M₂ := huniq.unique ⟨hM₁, hsub M₁ p₁ hp₁ hw⟩ ⟨hM₂, hsub M₂ p₂ hp₂ (hNeq ▸ hw)⟩
      subst hM12
      have hp12 : pt p₁ = pt p₂ := by
        have h1 := congrArg M₁.inv.act heq; rwa [M₁.undo, M₁.undo] at h1
      exact ⟨rfl, pt_inj hp12⟩
    -- Orientations of all M' ∈ P' lie in H := orientSet allowed R₀ ∈ orientFamily allowed!
    let H : Finset (Fin 8) := orientSet allowed R₀
    have hHmem : H ∈ orientFamily allowed := by
      simp only [orientFamily, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨R₀, hR₀d, hR₀a, hR₀b, rfl⟩
    let kOf (M' : Motion) (hM' : M' ∈ P') : Fin 8 :=
      Classical.choose (axisAligned_exists_d4 M' (hP'_axis M' hM'))
    have hkOf_spec (M' : Motion) (hM' : M' ∈ P') :
        M'.c = (d4Motion (kOf M' hM')).c ∧
        M'.s = (d4Motion (kOf M' hM')).s ∧
        M'.d = (d4Motion (kOf M' hM')).d :=
      Classical.choose_spec (axisAligned_exists_d4 M' (hP'_axis M' hM'))
    have hkOf_mem (M' : Motion) (hM' : M' ∈ P') : kOf M' hM' ∈ H := by
      rcases hM' with ⟨M, hMP, rfl⟩
      have hM' : R₀.comp M ∈ P' := ⟨M, hMP, rfl⟩
      have hlin := motion_comp_d4_lin R₀ M (kOf (R₀.comp M) hM')
        (hkOf_spec _ hM').1 (hkOf_spec _ hM').2.1 (hkOf_spec _ hM').2.2
      have hmem : R₀.inv.comp (d4Motion (kOf (R₀.comp M) hM')) ∈ allowed := by
        rw [motion_ext_lin hlin.1 hlin.2.1 hlin.2.2]
        exact hT M (hPsub hMP) _ _
      simp only [H, orientSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmem
    refine ⟨H, hHmem, ?_⟩
    -- Snap horizontal or vertical strips onto ℤ²!
    rcases centerTiling_strips hC with ⟨y₀, α, hα, hCeq⟩ | ⟨x₀, β, hβ, hCeq⟩
    · let snap (M' : Motion) (hM' : M' ∈ P') : Fin 8 × Cell :=
        (kOf M' hM', (⌊M'.a⌋, ⌊M'.b - y₀⌋))
      have hsnap_act (M' : Motion) (hM' : M' ∈ P') (p : Cell) (hp : p ∈ s) :
          ∃ i j : ℤ, M'.act (pt p) = (α j + i, y₀ + j) ∧
            (snap M' hM').2 + dihedral (snap M' hM').1.val p = (i, j) := by
        have hmemC : M'.act (pt p) ∈ C :=
          ⟨M'.comp (sh p), ⟨M', hM', p, hp, rfl⟩, motion_comp_shift_ab M' p.1 p.2⟩
        rw [hCeq] at hmemC
        obtain ⟨i, j, hij⟩ := hmemC
        have hact := d4_act_add M' (kOf M' hM') (hkOf_spec M' hM').1
          (hkOf_spec M' hM').2.1 (hkOf_spec M' hM').2.2 p
        rw [hact] at hij
        have hx := congrArg Prod.fst hij; have hy := congrArg Prod.snd hij
        dsimp at hx hy
        have hi : ⌊M'.a⌋ + (dihedral (kOf M' hM').val p).1 = i := by
          have h1 : ⌊M'.a + ((dihedral (kOf M' hM').val p).1 : ℝ)⌋ = ⌊α j + (i : ℝ)⌋ := by rw [hx]
          rw [Int.floor_add_intCast, Int.floor_add_intCast] at h1
          have hα0 : ⌊α j⌋ = 0 := Int.floor_eq_zero_iff.mpr (hα j)
          rw [hα0, zero_add] at h1; exact h1
        have hj : ⌊M'.b - y₀⌋ + (dihedral (kOf M' hM').val p).2 = j := by
          have hy' : M'.b - y₀ + ((dihedral (kOf M' hM').val p).2 : ℝ) = (j : ℝ) := by linarith
          have h1 : ⌊M'.b - y₀ + ((dihedral (kOf M' hM').val p).2 : ℝ)⌋ = ⌊(j : ℝ)⌋ := by rw [hy']
          rw [Int.floor_add_intCast, Int.floor_intCast] at h1; exact h1
        exact ⟨i, j, hact.symm ▸ hij, Prod.ext hi hj⟩
      let chosen : Set (Fin 8 × Cell) := {q | ∃ (M' : Motion) (hM' : M' ∈ P'), q = snap M' hM'}
      refine ⟨chosen, ?_, fun ⟨i, j⟩ => ?_⟩
      · rintro _ ⟨M', hM', rfl⟩; exact hkOf_mem M' hM'
      · have hmemC : (α j + i, y₀ + j) ∈ C := by rw [hCeq]; exact ⟨i, j, rfl⟩
        rcases hmemC with ⟨_, ⟨M', hM', p, hp, rfl⟩, hNab⟩
        dsimp only at hNab
        rw [motion_comp_shift_ab] at hNab
        obtain ⟨i', j', hij', hcov⟩ := hsnap_act M' hM' p hp
        have hi' : i' = i ∧ j' = j := by
          have he : (α j' + i', y₀ + j') = (α j + i, y₀ + j) := hij'.symm.trans hNab
          have hy : j' = j := by
            have := congrArg Prod.snd he; dsimp at this
            have : (j' : ℝ) = (j : ℝ) := by linarith
            exact_mod_cast this
          subst hy
          have hx : i' = i := by
            have := congrArg Prod.fst he; dsimp at this
            have : (i' : ℝ) = (i : ℝ) := by linarith
            exact_mod_cast this
          exact ⟨hx, rfl⟩
        rcases hi' with ⟨rfl, rfl⟩
        refine ⟨snap M' hM', ⟨⟨M', hM', rfl⟩, p, hp, hcov⟩, ?_⟩
        rintro _ ⟨⟨M₂, hM₂, rfl⟩, p₂, hp₂, hcov₂⟩
        obtain ⟨i₂, j₂, hij₂, hcov₂'⟩ := hsnap_act M₂ hM₂ p₂ hp₂
        have hij_eq : (i₂, j₂) = (i', j') := hcov₂'.symm.trans hcov₂
        have hi₂ : i₂ = i' := congrArg Prod.fst hij_eq
        have hj₂ : j₂ = j' := congrArg Prod.snd hij_eq
        subst hi₂ hj₂
        have hM2eq : M₂ = M' := (hpair_inj M₂ hM₂ p₂ hp₂ M' hM' p hp (hij₂.trans hNab.symm)).1
        subst hM2eq; rfl
    · let snap (M' : Motion) (hM' : M' ∈ P') : Fin 8 × Cell :=
        (kOf M' hM', (⌊M'.a - x₀⌋, ⌊M'.b⌋))
      have hsnap_act (M' : Motion) (hM' : M' ∈ P') (p : Cell) (hp : p ∈ s) :
          ∃ i j : ℤ, M'.act (pt p) = (x₀ + i, β i + j) ∧
            (snap M' hM').2 + dihedral (snap M' hM').1.val p = (i, j) := by
        have hmemC : M'.act (pt p) ∈ C :=
          ⟨M'.comp (sh p), ⟨M', hM', p, hp, rfl⟩, motion_comp_shift_ab M' p.1 p.2⟩
        rw [hCeq] at hmemC
        obtain ⟨i, j, hij⟩ := hmemC
        have hact := d4_act_add M' (kOf M' hM') (hkOf_spec M' hM').1
          (hkOf_spec M' hM').2.1 (hkOf_spec M' hM').2.2 p
        rw [hact] at hij
        have hx := congrArg Prod.fst hij; have hy := congrArg Prod.snd hij
        dsimp at hx hy
        have hi : ⌊M'.a - x₀⌋ + (dihedral (kOf M' hM').val p).1 = i := by
          have hx' : M'.a - x₀ + ((dihedral (kOf M' hM').val p).1 : ℝ) = (i : ℝ) := by linarith
          have h1 : ⌊M'.a - x₀ + ((dihedral (kOf M' hM').val p).1 : ℝ)⌋ = ⌊(i : ℝ)⌋ := by rw [hx']
          rw [Int.floor_add_intCast, Int.floor_intCast] at h1; exact h1
        have hj : ⌊M'.b⌋ + (dihedral (kOf M' hM').val p).2 = j := by
          have h1 : ⌊M'.b + ((dihedral (kOf M' hM').val p).2 : ℝ)⌋ = ⌊β i + (j : ℝ)⌋ := by rw [hy]
          rw [Int.floor_add_intCast, Int.floor_add_intCast] at h1
          have hβ0 : ⌊β i⌋ = 0 := Int.floor_eq_zero_iff.mpr (hβ i)
          rw [hβ0, zero_add] at h1; exact h1
        exact ⟨i, j, hact.symm ▸ hij, Prod.ext hi hj⟩
      let chosen : Set (Fin 8 × Cell) := {q | ∃ (M' : Motion) (hM' : M' ∈ P'), q = snap M' hM'}
      refine ⟨chosen, ?_, fun ⟨i, j⟩ => ?_⟩
      · rintro _ ⟨M', hM', rfl⟩; exact hkOf_mem M' hM'
      · have hmemC : (x₀ + i, β i + j) ∈ C := by rw [hCeq]; exact ⟨i, j, rfl⟩
        rcases hmemC with ⟨_, ⟨M', hM', p, hp, rfl⟩, hNab⟩
        dsimp only at hNab
        rw [motion_comp_shift_ab] at hNab
        obtain ⟨i', j', hij', hcov⟩ := hsnap_act M' hM' p hp
        have hi' : i' = i ∧ j' = j := by
          have he : (x₀ + i', β i' + j') = (x₀ + i, β i + j) := hij'.symm.trans hNab
          have hx : i' = i := by
            have := congrArg Prod.fst he; dsimp at this
            have : (i' : ℝ) = (i : ℝ) := by linarith
            exact_mod_cast this
          subst hx
          have hy : j' = j := by
            have := congrArg Prod.snd he; dsimp at this
            have : (j' : ℝ) = (j : ℝ) := by linarith
            exact_mod_cast this
          exact ⟨rfl, hy⟩
        rcases hi' with ⟨rfl, rfl⟩
        refine ⟨snap M' hM', ⟨⟨M', hM', rfl⟩, p, hp, hcov⟩, ?_⟩
        rintro _ ⟨⟨M₂, hM₂, rfl⟩, p₂, hp₂, hcov₂⟩
        obtain ⟨i₂, j₂, hij₂, hcov₂'⟩ := hsnap_act M₂ hM₂ p₂ hp₂
        have hij_eq : (i₂, j₂) = (i', j') := hcov₂'.symm.trans hcov₂
        have hi₂ : i₂ = i' := congrArg Prod.fst hij_eq
        have hj₂ : j₂ = j' := congrArg Prod.snd hij_eq
        subst hi₂ hj₂
        have hM2eq : M₂ = M' := (hpair_inj M₂ hM₂ p₂ hp₂ M' hM' p hp (hij₂.trans hNab.symm)).1
        subst hM2eq; rfl
  · rintro ⟨H, hHfam, chosen, hHsub, hcov⟩
    simp only [orientFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hHfam
    obtain ⟨R, _, _, _, rfl⟩ := hHfam
    let sh (p : Cell) : Motion := shiftMotion (p.1 : ℝ) (p.2 : ℝ)
    let F (p : Fin 8 × Cell) : Motion := R.inv.comp ((sh p.2).comp (d4Motion p.1))
    refine ⟨F '' chosen, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hkH : p.1 ∈ orientSet allowed R := hHsub p hp
      simp only [orientSet, Finset.mem_filter, Finset.mem_univ, true_and] at hkH
      have hlin : (F p).c = (R.inv.comp (d4Motion p.1)).c ∧
          (F p).s = (R.inv.comp (d4Motion p.1)).s ∧
          (F p).d = (R.inv.comp (d4Motion p.1)).d := by
        simp [F, sh, Motion.comp, shiftMotion]
      rw [motion_ext_lin hlin.1 hlin.2.1 hlin.2.2]
      exact hT _ hkH _ _
    · have hmp := (motion_measurePreserving R).quasiMeasurePreserving.ae ae_cell
      filter_upwards [hmp] with z hz
      obtain ⟨w, hw⟩ := hz
      obtain ⟨p, ⟨hp, x, hx, he⟩, hu⟩ := hcov w
      have hmem (q : Fin 8 × Cell) :
          z ∈ (F q).home '' solid s ↔ ∃ y ∈ s, Near (R.home z) (pt (q.2 + dihedral q.1.val y)) := by
        have h1 : z ∈ (F q).home '' solid s ↔
            R.home z ∈ ((sh q.2).comp (d4Motion q.1)).home '' solid s := by
          constructor
          · rintro ⟨u, hu, rfl⟩
            refine ⟨u, hu, ?_⟩
            rw [home_apply, home_apply, home_apply]
            simp only [F, Motion.comp_act, R.redo]
          · rintro ⟨u, hu, heq⟩
            refine ⟨u, hu, ?_⟩
            rw [home_apply]
            simp only [F, Motion.comp_act]
            rw [home_apply, home_apply, Motion.comp_act] at heq
            rw [heq, R.undo]
        rw [h1]
        have h2 : ((sh q.2).comp (d4Motion q.1)).home '' solid s =
            ⋃ y ∈ s, ((sh (q.2 + dihedral q.1.val y)).home '' unitSq) := by
          rw [solid_eq_iUnion_unitSq, image_iUnion₂]
          refine iUnion₂_congr fun y _ => ?_
          have hlin : (((sh q.2).comp (d4Motion q.1)).comp (sh y)).c *
              (((sh q.2).comp (d4Motion q.1)).comp (sh y)).s = 0 := by
            have := motion_comp_shift_lin ((sh q.2).comp (d4Motion q.1)) y.1 y.2
            rw [this.1, this.2.1]
            rcases q with ⟨qk, qt⟩
            fin_cases qk <;> simp [sh, Motion.comp, shiftMotion, d4Motion]
          have hab : ((((sh q.2).comp (d4Motion q.1)).comp (sh y)).a,
              (((sh q.2).comp (d4Motion q.1)).comp (sh y)).b) =
              pt (q.2 + dihedral q.1.val y) := by
            rw [motion_comp_shift_ab, Motion.comp_act]
            change (sh q.2).act ((d4Motion q.1).act (pt y)) = pt (q.2 + dihedral q.1.val y)
            rw [d4Motion_act_pt, shift_act_pt]
            simp [pt]
          have heq1 : ((sh q.2).comp (d4Motion q.1)).home '' ((sh y).home '' unitSq) =
              (((sh q.2).comp (d4Motion q.1)).comp (sh y)).home '' unitSq := by
            ext u; constructor
            · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, Motion.comp_act _ _ v⟩
            · rintro ⟨v, hv, rfl⟩; exact ⟨(sh y).act v, ⟨v, hv, rfl⟩, (Motion.comp_act _ _ v).symm⟩
          rw [heq1, (axis_image_unitSq _ hlin).1,
              (axis_image_unitSq (sh (q.2 + dihedral q.1.val y)) (by simp [sh, shiftMotion])).1]
          have ha : (((sh q.2).comp (d4Motion q.1)).comp (sh y)).a =
              (sh (q.2 + dihedral q.1.val y)).a := by
            have := congrArg Prod.fst hab; simpa [pt, sh, shiftMotion] using this
          have hb : (((sh q.2).comp (d4Motion q.1)).comp (sh y)).b =
              (sh (q.2 + dihedral q.1.val y)).b := by
            have := congrArg Prod.snd hab; simpa [pt, sh, shiftMotion] using this
          rw [ha, hb]
        rw [h2]
        simp only [mem_iUnion, exists_prop]
        refine exists_congr fun y => and_congr_right fun _ => ?_
        rw [(axis_image_unitSq (sh (q.2 + dihedral q.1.val y)) (by simp [sh, shiftMotion])).1]
        simp only [mem_prod, mem_Icc, Near, sh, shiftMotion, pt, abs_le]
        constructor <;> rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      refine ⟨F p, ⟨⟨p, hp, rfl⟩, (hmem p).mpr ⟨x, hx, ?_⟩⟩, ?_⟩
      · rw [he]; exact ⟨hw.1.le, hw.2.le⟩
      · rintro _ ⟨⟨q, hq, rfl⟩, hqz⟩
        obtain ⟨y, hy, hnear⟩ := (hmem q).mp hqz
        exact congrArg F (hu q ⟨hq, y, hy, (near_unique hw hnear).symm⟩)

theorem planeTiles_coRE_of_translationInvariant {allowed : Set Motion}
    (hT : TranslationInvariantM allowed) :
    LeanWang.CoREPred fun s : Shape =>
      ∃ P ⊆ allowed, ∀ᵐ z : Plane, ∃! M ∈ P, z ∈ M.home '' solid s := by
  exact (coREPred_exists_finset (orientFamily allowed) TilesWith
    fun H _ => tilesWith_coRE H).of_eq fun s => not_congr (gridSnap_iff hT s).symm

end OneTile.FourKey

