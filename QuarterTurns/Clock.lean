import QuarterTurns.Activity
import QuarterTurns.Blocks
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.FieldSimp

/-! Rotation-compatible clock offsets. Use the identity on the matching
quadratic classes, and a single nonsquare multiplier on the other class. -/

namespace QuarterTurns.Clock
open Function
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem sign : Activity.Sign (quadraticChar F) :=
  ⟨quadraticChar_zero, fun _ h => quadraticChar_dichotomy h⟩

private theorem sum_bij (f : F → F) (hf : Injective f) (h : ringChar F ≠ 2) :
    ∑ x, quadraticChar F (f x) = 0 := by
  rw [← quadraticChar_sum_zero (F := F) h]
  exact (Equiv.ofBijective f hf.bijective_of_finite).sum_comp (quadraticChar F)

/-- Substitution by 2 - 1/x, counting x=0 separately. -/
theorem character_sum (h : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F x * quadraticChar F (2*x-1) = -quadraticChar F 2 := by
  classical
  have he (x : F) : quadraticChar F x * quadraticChar F (2*x-1) =
      quadraticChar F (2-x⁻¹) - (if (0 : F) = x then quadraticChar F 2 else 0) := by
    by_cases hx : x = 0
    · simp [hx]
    rw [ite_eq_right (Ne.symm hx), sub_zero, ← map_mul,
      show x*(2*x-1) = x^2 * (2-x⁻¹) from by field_simp,
      map_mul, quadraticChar_sq_one' hx, one_mul]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, sum_bij (fun x : F => 2-x⁻¹)
    (by intro x y he; simpa using he) h]
  simp

structure Multiplier (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  d : F
  flip : quadraticChar F d = -1
  keep : quadraticChar F (2*d-1) = 1

theorem exists_multiplier (h : ringChar F ≠ 2) (two : (2 : F) ≠ 0)
    (big : 5 < Fintype.card F) : Nonempty (Multiplier F) := by
  classical
  let c := quadraticChar F
  have hb (x : F) : -1 ≤ c x ∧ c x ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx,c]
    rcases quadraticChar_dichotomy hx with e|e <;> simp [c,e]
  by_contra hn
  have point (x : F) : 1 + c (2*x-1) - c x - c x*c (2*x-1) ≤
      (if 0 = x then (2 : ℤ) else 0) + (if (2 : F)⁻¹ = x then (2 : ℤ) else 0) := by
    by_cases hx : x = 0
    · subst x
      have ha := hb (-1)
      simp [show c 0 = 0 from quadraticChar_zero, inv_ne_zero two]
      omega
    by_cases hy : 2*x-1 = 0
    · have he : (2 : F)⁻¹ = x := by
        apply mul_left_cancel₀ two
        rw [mul_inv_cancel₀ two, (sub_eq_zero.mp hy)]
      have ha := hb x
      rw [hy, show c 0 = 0 from quadraticChar_zero, ite_eq_left he]
      simp [Ne.symm hx]
      omega
    have hh : ¬ (c x = -1 ∧ c (2*x-1) = 1) := fun he => hn ⟨x,he.1,he.2⟩
    rcases sign.2 x hx with hx'|hx' <;> rcases sign.2 _ hy with hy'|hy' <;>
      simp [c,hx',hy'] at hh ⊢ <;> split_ifs <;> omega
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  have he := sum_bij (fun x : F => 2*x-1)
    (by intro x y e; exact mul_left_cancel₀ two (sub_left_inj.mp e)) h
  simp only [c, Finset.sum_sub_distrib, Finset.sum_add_distrib, he,
    quadraticChar_sum_zero h, character_sum h, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have : -1 ≤ quadraticChar F 2 := (hb 2).1
  omega


variable {G : Type} [Field G] [Fintype G] [DecidableEq G]
variable (a : Multiplier F) (b : Multiplier G)

theorem Multiplier.nz (m : Multiplier F) : m.d ≠ 0 := by
  intro he
  have hh := m.flip
  simp [he] at hh

def weight (p : F × G) := quadraticChar F p.1 * quadraticChar G p.2

def e (p : F × G) : F × G :=
  if weight p = -1 then (a.d*p.1,p.2) else p

def reindex (p : F × G) : F × G :=
  if weight p = -1 then (a.d*p.1,b.d⁻¹*p.2) else p

def rho (p : F × G) := (p.1 - (e a p).1, (reindex a b p).2 - p.2)

private theorem flip_inv (m : Multiplier F) : quadraticChar F m.d⁻¹ = -1 := by
  have he := map_mul (quadraticChar F) m.d m.d⁻¹
  rw [mul_inv_cancel₀ m.nz, map_one, m.flip] at he
  omega

private theorem reweight (p : F × G) : weight (reindex a b p) = weight p := by
  unfold reindex
  split
  · simp [weight, map_mul, a.flip, flip_inv b]
  · rfl

theorem reindex_inj : Injective (reindex a b) := by
  intro p q he
  have hw : weight p = weight q := by rw [← reweight a b p, he, reweight]
  unfold reindex at he
  rw [hw] at he
  split at he
  · exact Prod.ext (mul_left_cancel₀ a.nz (congrArg Prod.fst he))
      (mul_left_cancel₀ (inv_ne_zero b.nz) (congrArg Prod.snd he))
  · exact he

def scale (p : F × G) : F × G :=
  if weight p = -1 then ((2*a.d-1)*p.1,p.2) else p

theorem scale_inj : Injective (scale (G := G) a) := by
  have hk : 2*a.d-1 ≠ 0 := by
    intro he
    have hh := a.keep
    simp [he] at hh
  have keep (p : F × G) : weight (scale a p) = weight p := by
    unfold scale
    split
    · simp [weight,map_mul,a.keep]
    · rfl
  intro p q he
  have hw : weight p = weight q := by rw [← keep p,he,keep]
  unfold scale at he
  rw [hw] at he
  split at he
  · exact Prod.ext (mul_left_cancel₀ hk (congrArg Prod.fst he)) (Prod.mk.inj he).2
  · exact he

theorem plus_row (p : F × G) :
    ((e a p).1 + (rho a b p).1, (e a p).2) = p := by
  simp [rho,e]
  split <;> simp

theorem minus_row (p : F × G) :
    ((e a p).1 - (rho a b p).1, (e a p).2) = scale a p := by
  unfold rho e scale
  split <;> simp [Prod.ext_iff]; ring

theorem plus_col (p : F × G) :
    ((e a p).1, (e a p).2 + (rho a b p).2) = reindex a b p := by
  unfold rho e reindex
  split <;> simp

theorem minus_col (p : F × G) :
    ((e a p).1, (e a p).2 - (rho a b p).2) = (scale b (reindex a b p).swap).swap := by
  have hs : weight (reindex a b p).swap = weight p := by
    rw [← reweight a b p]
    simp [weight,mul_comm]
  unfold scale
  rw [hs]
  unfold rho e reindex
  split
  · simp only [Prod.swap_prod_mk, Prod.mk.injEq, true_and]
    field_simp [b.nz]
    ring
  · simp

/-- Both relative signs between clock and output give block inversions. -/
def offsets (rev : Bool) : Blocks.Clock F G where
  e := e a
  ρ := fun p => Position.signed rev (rho a b p)
  row := by
    cases rev
    · simp only [Position.signed, Bool.false_eq_true, ite_false, plus_row]
      exact fun _ _ h => h
    · simp only [Position.signed, ite_true, Prod.fst_neg, ← sub_eq_add_neg, minus_row]
      exact scale_inj a
  col := by
    cases rev
    · simp only [Position.signed, Bool.false_eq_true, ite_false, plus_col]
      exact reindex_inj a b
    · simp only [Position.signed, ite_true, Prod.snd_neg, ← sub_eq_add_neg, minus_col]
      exact Prod.swap_injective.comp ((scale_inj b).comp
        (Prod.swap_injective.comp (reindex_inj a b)))


private theorem wt_cases (p : F × G) :
    weight p = -1 ∨ weight p = 0 ∨ weight p = 1 := by
  by_cases h : p.1 = 0
  · simp [weight,h]
  by_cases k : p.2 = 0
  · simp [weight,k]
  rcases quadraticChar_dichotomy h with hx|hx <;>
    rcases quadraticChar_dichotomy k with hy|hy <;> simp [weight,hx,hy]

/-- The clock has exactly the required multiplicity function, expressed
by summation against every test function. -/
theorem multiplicity (f : F × G → ℤ) :
    ∑ d, f (e a d) = ∑ p, f p * (1 + weight p) := by
  let T (p : F × G) := (a.d*p.1,p.2)
  let g (p : F × G) := if weight p = 1 then f p else 0
  have ti : Injective T := by
    intro x y he
    exact Prod.ext (mul_left_cancel₀ a.nz (Prod.mk.inj he).1) (Prod.mk.inj he).2
  have hw (p : F × G) : weight (T p) = -weight p := by
    simp [weight,T,map_mul,a.flip]
  have point (p : F × G) : f (e a p) = f p * (1 + weight p) + (g (T p) - g p) := by
    unfold g
    rw [hw]
    rcases wt_cases p with h|h|h <;> simp [e,h,T]; ring
  simp_rw [point]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    show ∑ p, g (T p) = ∑ p, g p from (Equiv.ofBijective T ti.bijective_of_finite).sum_comp g,
    sub_self, add_zero]

/-- Uniform target counts are impossible for an inactive line. The variables
i,j index the histogram of source symbols and d ranges over clock offsets. -/
theorem no_uniform (Q : F → G → ℤ) (nonneg : ∀ i j, 0 ≤ Q i j)
    (L : ℕ) (total : (∑ i, ∑ j, Q i j) = (L : ℤ))
    (small : L < Fintype.card G) (nd : ¬ Fintype.card F ∣ L)
    (cover : ∀ x y, (∑ d : F × G, Q (x-(e a d).1) (y-(e a d).2)) = (L : ℤ)) :
    False := by
  apply Activity.obstruction (sign (F := F)) (sign (F := G)) Q nonneg L total small nd
  intro x y
  rw [← cover x y, multiplicity a (fun p : F × G => Q (x-p.1) (y-p.2)), Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun i => ?_)
  refine Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun j => ?_)
  simp [weight]


variable {V K : Type} [Fintype V] [Fintype K] [Nonempty K]

/-- At fixed target inputs, let v index the source positions, k the
source private digit, and d the clock batch. Exact coverage after summing
over the free output coordinates implies the displayed count. -/
theorem activity (c : V → K → F × G)
    (small : Fintype.card V < Fintype.card G)
    (nd : ¬ Fintype.card F ∣ Fintype.card V)
    (count : ∀ t : F × G,
      (∑ d, ∑ v, ∑ k, if c v k + e a d = t then (1:ℤ) else 0) =
        Fintype.card V * (Fintype.card K : ℤ)) :
    ∃ v k k', c v k ≠ c v k' := by
  by_contra! h
  obtain ⟨k₀⟩ := ‹Nonempty K›
  let Q (x : F) (y : G) := ∑ v, if c v k₀ = (x,y) then (1:ℤ) else 0
  apply no_uniform a Q _ (Fintype.card V) _ small nd
  · intro x y
    have hc := count (x,y)
    have one (d : F × G) (v : V) (k : K) :
        c v k + e a d = (x,y) ↔ c v k₀ = (x-(e a d).1,y-(e a d).2) := by
      rw [h v k k₀, ← eq_sub_iff_add_eq]
      rfl
    simp_rw [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hc
    rw [mul_comm (Fintype.card V : ℤ)] at hc
    exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := K) :
      (Fintype.card K : ℤ) ≠ 0) hc
  · intro i j
    apply Finset.sum_nonneg
    intro v _
    split <;> decide
  · unfold Q
    rw [← Fintype.sum_prod_type (fun p : F × G =>
      ∑ v, if c v k₀ = p then (1:ℤ) else 0), Finset.sum_comm]
    simp

/-- An exact local inversion, with unrestricted hidden coordinates, forces
activity. Only its first output coordinate needs to be known. -/
theorem activity_of_bijective (c : V → K → F × G)
    (small : Fintype.card V < Fintype.card G)
    (nd : ¬ Fintype.card F ∣ Fintype.card V)
    (other : (F × G) → V → K → V × K)
    (exactCover : Bijective (fun p : (F × G) × V × K =>
      (c p.2.1 p.2.2 + e a p.1, other p.1 p.2.1 p.2.2))) :
    ∃ v k k', c v k ≠ c v k' := by
  apply activity a c small nd
  intro t
  have he := (Equiv.ofBijective _ exactCover).sum_comp
    (fun p : (F × G) × V × K => if p.1 = t then (1:ℤ) else 0)
  refine Eq.trans ?_ (he.trans ?_)
  · symm; rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro d _
    conv_lhs => rw [Fintype.sum_prod_type]
    rfl
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp

end QuarterTurns.Clock
