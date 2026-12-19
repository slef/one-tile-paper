import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

/-! A parity proof of the counting obstruction in Lemma 4. We need
only zero at zero and odd values away from zero. Reducing the convolution
modulo two determines all pairwise differences modulo two. Dividing by two
and repeating forces the differences to vanish over the integers. -/

namespace QuarterTurns.Activity

variable {A B : Type} [Fintype A] [AddCommGroup A] [Fintype B] [AddCommGroup B]

def Sign (χ : A → ℤ) := χ 0 = 0 ∧ ∀ x, x ≠ 0 → χ x = 1 ∨ χ x = -1

def conv (χ f : A → ℤ) (x : A) := ∑ i, f i * χ (x-i)

private theorem parity {χ : A → ℤ} (hχ : Sign χ) (f : A → ℤ) (x : A) :
    2 ∣ conv χ f x - ((∑ i, f i) - f x) := by
  classical
  have hx : f x = ∑ i, if x = i then f i else 0 := by simp
  conv_rhs => rhs; rw [hx]
  unfold conv
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  by_cases h : x = i
  · simp [h, hχ.1]
  · rw [ite_eq_right h]
    rcases hχ.2 _ (sub_ne_zero.mpr h) with e|e <;> rw [e] <;> omega

theorem rigid {χ : A → ℤ} (hχ : Sign χ) (f : A → ℤ)
    (hc : ∀ x y, conv χ f x = conv χ f y) (x y : A) : f x = f y := by
  suffices ∀ n : ℕ, ∀ g : A → ℤ, ∀ _ : ∀ i j, conv χ g i = conv χ g j,
      (g x - g y).natAbs = n → g x = g y from this _ f hc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hg hn
    by_cases eq : g x = g y
    · exact eq
    have even (i : A) : 2 ∣ g i - g y := by
      have ha := parity hχ g i
      have hb := parity hχ g y
      rw [hg i y] at ha
      omega
    choose u hu using even
    have formula (i : A) : conv χ g i = 2 * conv χ u i + g y * ∑ k, χ k := by
      unfold conv
      rw [← (Equiv.subLeft i).sum_comp χ, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      change g k * χ (i-k) = 2 * (u k * χ (i-k)) + g y * χ (i-k)
      rw [show g k = 2 * u k + g y by have := hu k; omega]
      ring
    have hu' (i j : A) : conv χ u i = conv χ u j := by
      have he := hg i j
      rw [formula,formula] at he
      omega
    have hi := hu x
    have hj := hu y
    have he := ih (u x - u y).natAbs (by omega) u hu' rfl
    omega

/-- After subtracting the constant part of μ, the two-dimensional
convolution is zero. Its nonnegative histogram must have repeated rows. -/
theorem obstruction {χ : A → ℤ} {ψ : B → ℤ} (hχ : Sign χ) (hψ : Sign ψ)
    (Q : A → B → ℤ) (nonneg : ∀ i j, 0 ≤ Q i j)
    (L : ℕ) (total : (∑ i, ∑ j, Q i j) = (L : ℤ))
    (small : L < Fintype.card B) (nd : ¬ Fintype.card A ∣ L)
    (cover : ∀ x y, (∑ i, ∑ j, Q i j * (1 + χ (x-i)*ψ (y-j))) = (L : ℤ)) :
    False := by
  have van (x : A) (y : B) : conv χ (fun i => conv ψ (Q i) y) x = 0 := by
    have he := cover x y
    rw [← total, ← sub_eq_zero, ← Finset.sum_sub_distrib] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [← Finset.sum_sub_distrib, conv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have mix (i i' : A) (j j' : B) : Q i j - Q i' j = Q i j' - Q i' j' := by
    have hh (y : B) : conv ψ (fun t => Q i t - Q i' t) y = 0 := by
      have he := rigid hχ (fun r => conv ψ (Q r) y)
        (fun x z => (van x y).trans (van z y).symm) i i'
      simpa only [conv, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using he
    exact rigid hψ _ (fun x z => (hh x).trans (hh z).symm) j j'
  have blank : ∃ j, ∀ i, Q i j = 0 := by
    by_contra! h
    have low (j : B) : 1 ≤ ∑ i, Q i j := by
      obtain ⟨i,hi⟩ := h j
      have := Finset.single_le_sum (s := Finset.univ) (f := fun t => Q t j)
        (fun t _ => nonneg t j) (Finset.mem_univ i)
      have := nonneg i j
      omega
    have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => low j)
    rw [Finset.sum_comm, total] at he
    simp at he
    omega
  obtain ⟨j,hj⟩ := blank
  have row (i : A) (k : B) : Q i k = Q 0 k := by
    have := mix i 0 k j
    rw [hj,hj] at this
    omega
  apply nd
  apply Int.natCast_dvd_natCast.mp
  refine ⟨∑ k, Q 0 k, ?_⟩
  rw [← total]
  simp_rw [row]
  simp

end QuarterTurns.Activity
