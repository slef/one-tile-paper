import QuarterTurns.Compiled

/-! CRT for a finite collection of prime squares. The same choice of
eigenbasis is used for the inputs and the opposite outputs. -/
namespace QuarterTurns.Layers
open Function Square
variable {I : Type} (m : I → ℕ) (cop : Pairwise (fun i j => (m i).Coprime (m j)))

include cop in
theorem aligned_product (s : Finset I) (x y : Cell) :
    Aligned ((∏ i ∈ s, m i : ℕ) : ℤ) x y ↔ ∀ i ∈ s, Aligned (m i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aligned_iff,Int.modEq_one]
  | @insert i s hi ih =>
    have h : (m i).Coprime (∏ j ∈ s, m j) :=
      Nat.Coprime.prod_right (fun j hj => cop (by rintro rfl; contradiction))
    rw [Finset.prod_insert hi,split h,ih]
    simp

include cop in
theorem many (s : Finset I) (x : I → Cell) :
    ∃ z, ∀ i ∈ s, Aligned (m i) z (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ := ih
    have h : (m i).Coprime (∏ j ∈ s, m j) :=
      Nat.Coprime.prod_right (fun j hj => cop (by rintro rfl; contradiction))
    obtain ⟨z,hz,he⟩ := joint h (x i) y
    refine ⟨z,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact hz
    · rw [← modulo, (modulo _ _ _).mpr ((aligned_product m cop s _ _).mp he j hs)]
      exact (modulo _ _ _).mpr (hy j hs)

variable (d : ∀ i, Eigen.Data (m i))

def coordinates : Cell →+ (∀ i, Sq (m i)) where
  toFun x i := d i |>.basis (reduce (m i) x)
  map_zero' := by ext i <;> simp
  map_add' x y := by ext i <;> simp

variable [Fintype I]

include cop in
theorem coordinates_onto : Surjective (coordinates m d) := by
  intro u
  choose x hx using (fun i => onto (m i) ((d i).basis.symm (u i)))
  obtain ⟨z,hz⟩ := many m cop Finset.univ x
  refine ⟨z,funext fun i => ?_⟩
  change (d i).basis (reduce (m i) z) = u i
  rw [(modulo _ _ _).mpr (hz i (Finset.mem_univ _)),hx,AddEquiv.apply_symm_apply]

include cop in
theorem coordinates_same (x y : Cell) :
    coordinates m d x = coordinates m d y ↔ Aligned ((∏ i, m i : ℕ) : ℤ) x y := by
  rw [aligned_product m cop,funext_iff]
  simp only [coordinates,AddMonoidHom.coe_mk,ZeroHom.coe_mk,EmbeddingLike.apply_eq_iff_eq,
    modulo,Finset.mem_univ,true_implies]

end QuarterTurns.Layers
