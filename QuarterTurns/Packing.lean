import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! Density and compactness in Lemma 2. A telescoping argument avoids
asymptotic box counts and works in any abelian group. -/

namespace QuarterTurns.Packing

variable {G I : Type} [AddCommGroup G]

/-- A sum of finitely many bounded integer differences cannot be
strictly positive everywhere. Average along one direction at a time. -/
theorem telescope (s : Finset I) (v : I → G) (f : I → G → ℤ) (M : ℕ)
    (bound : ∀ i x, 0 ≤ f i x ∧ f i x ≤ M) :
    ∃ x, ∑ i ∈ s, (f i x - f i (x+v i)) ≤ 0 := by
  classical
  induction s using Finset.induction_on generalizing f M with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    let n := M+1
    let h (i : I) (x : G) := ∑ k ∈ Finset.range n, f i (x+k • v j)
    have hb (i : I) (x : G) : 0 ≤ h i x ∧ h i x ≤ ((n*M : ℕ) : ℤ) := by
      constructor
      · exact Finset.sum_nonneg fun k _ => (bound _ _).1
      · have he := Finset.sum_le_sum (s := Finset.range n)
          (fun k _ => (bound i (x+k • v j)).2)
        simpa [h] using he
    obtain ⟨x,hx⟩ := ih h (n*M) hb
    by_contra! hpos
    have low := Finset.sum_le_sum (s := Finset.range n) (fun k _ =>
      show (1:ℤ) ≤ ∑ i ∈ insert j s, (f i (x+k • v j) - f i (x+k • v j+v i))
      from hpos _)
    have main : (∑ k ∈ Finset.range n,
        (f j (x+k • v j) - f j (x+k • v j+v j))) = f j x - f j (x+n • v j) := by
      simpa only [zero_smul,add_zero,add_smul,one_smul,add_assoc] using
        Finset.sum_range_sub' (fun k : ℕ => f j (x+k • v j)) n
    have rest : (∑ k ∈ Finset.range n, ∑ i ∈ s,
        (f i (x+k • v j) - f i (x+k • v j+v i))) =
        ∑ i ∈ s, (h i x - h i (x+v i)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      unfold h
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [add_right_comm x _ (v i)]
    simp only [Finset.sum_insert hj, Finset.sum_add_distrib, main, rest,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at low
    have := (bound j x).2
    have := (bound j (x+n • v j)).1
    omega

variable {A : Type} [Fintype A]

/-- A indexes the coset representatives in the disjoint union of W_i.
All representatives of a given colour use the same centre indicator.
Q lists a complete square on the same number of indices. -/
def holes (Q : A → G) (C : A → G → ℤ) (x : G) : ℤ :=
  ∑ a, (1 - ∑ b, C a (x-Q b))

theorem common_patch (W Q : A → G) (C : A → G → ℤ)
    (bounds : ∀ a x, 0 ≤ C a x ∧ C a x ≤ 1)
    (exactW : ∀ x, ∑ a, C a (x-W a) = 1)
    (pack : ∀ a x, ∑ b, C a (x-Q b) ≤ 1) (K : Finset G) :
    ∃ t, ∀ x ∈ K, ∀ a, ∑ b, C a (t+x-Q b) = 1 := by
  classical
  let f (i : A × A) (t : G) := ∑ x ∈ K, C i.1 (t+x-W i.1)
  let v (i : A × A) := W i.1 - Q i.2
  have bound (i : A × A) (t : G) : 0 ≤ f i t ∧ f i t ≤ (K.card : ℤ) := by
    refine ⟨Finset.sum_nonneg fun _ _ => (bounds _ _).1, ?_⟩
    simpa [f] using Finset.sum_le_sum (s := K) (fun x _ => (bounds i.1 (t+x-W i.1)).2)
  obtain ⟨t,ht⟩ := telescope Finset.univ v f K.card bound
  have eq : (∑ i : A × A, (f i t - f i (t+v i))) = ∑ x ∈ K, holes Q C (t+x) := by
    unfold f
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    unfold holes
    simp_rw [Finset.sum_sub_distrib, exactW]
    have he (a b : A) : t+v (a,b)+x-W a = t+x-Q b := by unfold v; dsimp; abel
    simp only [he]
    rw [Finset.sum_comm (f := fun b a => C a (t+x-Q b))]
  rw [eq] at ht
  have hn (z : G) : 0 ≤ holes Q C z :=
    Finset.sum_nonneg fun a _ => sub_nonneg.mpr (pack a z)
  refine ⟨t,fun x hx a => ?_⟩
  have hx' : holes Q C (t+x) ≤ 0 :=
    (Finset.single_le_sum (f := fun z => holes Q C (t+z)) (fun _ _ => hn _) hx).trans ht
  have ha : 1 - ∑ b, C a (t+x-Q b) ≤ 0 :=
    (Finset.single_le_sum (f := fun i => 1 - ∑ b, C i (t+x-Q b))
      (fun i _ => sub_nonneg.mpr (pack i _)) (Finset.mem_univ a)).trans hx'
  exact le_antisymm (pack _ _) (sub_nonpos.mp ha)


/-- One compact space of choices of both anchor sets. The closed
subspace S imposes the original tiling equations. Its translation
invariance lets the finite hole-free patches be moved to the origin. -/
theorem fill {X : Type} [TopologicalSpace X] (S : Set X) (compact : IsCompact S)
    (W Q : A → G) (C : X → A → G → ℤ)
    (cont : ∀ a z, Continuous fun x => C x a z)
    (x₀ : X) (translate : ∀ t : G, ∃ x ∈ S, ∀ a z, C x a z = C x₀ a (t+z))
    (bounds : ∀ a x, 0 ≤ C x₀ a x ∧ C x₀ a x ≤ 1)
    (exactW : ∀ x, ∑ a, C x₀ a (x-W a) = 1)
    (pack : ∀ a x, ∑ b, C x₀ a (x-Q b) ≤ 1) :
    ∃ x ∈ S, ∀ a z, ∑ b, C x a (z-Q b) = 1 := by
  let U (z : G) : Set X := {x | ∀ a, ∑ b, C x a (z-Q b) = 1}
  have closed (z : G) : IsClosed (U z) := by
    change IsClosed {x | ∀ a, ∑ b, C x a (z-Q b) = 1}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_eq
      (continuous_finsetSum _ (fun b _ => cont a (z-Q b))) continuous_const
  have patches (K : Finset G) : (S ∩ ⋂ z ∈ K, U z).Nonempty := by
    obtain ⟨t,ht⟩ := common_patch W Q (C x₀) bounds exactW pack K
    obtain ⟨x,hx,he⟩ := translate t
    refine ⟨x,hx,Set.mem_iInter₂.mpr (fun z hz a => ?_)⟩
    simp_rw [he, ← add_sub_assoc]
    exact ht z hz a
  obtain ⟨x,hx,hu⟩ := compact.inter_iInter_nonempty U closed patches
  exact ⟨x,hx,fun a z => Set.mem_iInter.mp hu z a⟩

end QuarterTurns.Packing
