import QuarterTurns.Square
import QuarterTurns.Lift

namespace QuarterTurns.Square
open Function
variable {A : Type} [Fintype A]

theorem sum_one {I : Type} [Fintype I] (f : I → Fin 2) :
    (∑ i, ((f i).val : ℤ)) = 1 ↔ ∃! i, f i = 1 := by
  classical
  have he (i : I) : ((f i).val : ℤ) = ↑(if f i = 1 then 1 else 0 : ℕ) := by
    split <;> omega
  simp_rw [he]
  rw [← Nat.cast_sum, ← Finset.card_filter, Nat.cast_eq_one,
    Finset.card_eq_one_iff_existsUnique]
  simp

def Assembled (M : Mask A) (L : A → Shape) (S : Shape) :=
  ∀ x, x ∈ S ↔ ∃ a v, v ∈ L a ∧ x = M.W a + M.m • v

def HasBars (U : Table) (L : Shape) (d : ℤ) :=
  ∀ k v, (k,v) ∈ U ↔ PairCovers L d (k,0) v

/- Each packed cell has one residue tag, then one unscaled position. -/
namespace Mask
variable (M : Mask A)

abbrev Index := Σ a : A, ↥(M.U a)

def anchor (z : Cell) (i : M.Index) : Bool × Cell :=
  (i.2.val.1,z-M.W i.1-M.m • i.2.val.2)

omit [Fintype A] in
theorem anchor_inj (z : Cell) : Injective (M.anchor z) := by
  rintro ⟨a,⟨⟨k,u⟩,hu⟩⟩ ⟨b,⟨⟨l,v⟩,hv⟩⟩ he
  simp only [anchor,Prod.mk.injEq,sub_sub,sub_right_inj] at he
  obtain ⟨rfl,h⟩ := he
  have eq : (a,u) = (b,v) := M.fundamental.1 h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

theorem valid_iff (X : Config) :
    M.Valid X ↔ ∀ z, ∃! i, X (M.anchor z i) = 1 := by
  apply forall_congr'
  intro z
  rw [← sum_one (fun i => X (M.anchor z i)), Fintype.sum_sigma]
  unfold count anchor
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.sum_finset_coe (fun p : Bool × Cell =>
    ((X (p.1,z-M.W i-M.m • p.2)).val : ℤ)) (M.U i)).symm

variable {M} {L : A → Shape} {S : Shape} {d : ℤ}

private theorem scale_step (k : Bool) (m d : ℤ) :
    m • (if k then ((0,d) : Cell) else (d,0)) =
    if k then (0,m*d) else (m*d,0) := by
  cases k <;> simp

omit [Fintype A] in
theorem covers_iff (assembly : Assembled M L S)
    (bars : ∀ a, HasBars (M.U a) (L a) d) (p : Bool × Cell) (z : Cell) :
    PairCovers S (M.m*d) p z ↔ ∃ i, M.anchor z i = p := by
  rcases p with ⟨k,t⟩
  let step : Cell := if k then (0,d) else (d,0)
  have esc : M.m • step = if k then (0,M.m*d) else (M.m*d,0) := scale_step k M.m d
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨a,v,hv,rfl⟩ := (assembly x).mp hx
    have place (u : Cell) (hu : PairCovers (L a) d (k,0) u)
        (eq : z = t + (M.W a + M.m • u)) : ∃ i, M.anchor z i = (k,t) :=
      ⟨⟨a,⟨(k,u),(bars a k u).mpr hu⟩⟩, by simp only [anchor,eq,Prod.mk.injEq]; exact ⟨trivial,by abel⟩⟩
    simp only [← esc] at hz
    rcases hz with h|h|h
    · exact place v ⟨v,hv,Or.inl (zero_add v).symm⟩ h
    · apply place (v+step) ⟨v,hv,Or.inr (Or.inl (by simp [step]))⟩
      rw [h,smul_add]; abel
    · apply place (v-step) ⟨v,hv,Or.inr (Or.inr (by simp [step]))⟩
      rw [h,smul_sub]; abel
  · rintro ⟨⟨a,⟨⟨j,u⟩,hu⟩⟩,he⟩
    simp only [anchor,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨v,hv,h⟩ := (bars a j u).mp hu
    refine ⟨_,(assembly _).mpr ⟨a,v,hv,rfl⟩,?_⟩
    simp only [zero_add] at h
    simp only [← esc]
    rcases h with rfl|rfl|rfl
    · left; abel
    · right; left; rw [smul_add]; abel
    · right; right; rw [smul_sub]; abel

open scoped Classical in
theorem valid_of_pair (assembly : Assembled M L S) (bars : ∀ a, HasBars (M.U a) (L a) d)
    (P : Set (Bool × Cell)) (hP : ∀ z, ∃! p, p ∈ P ∧ PairCovers S (M.m*d) p z) :
    M.Valid (fun p => if p ∈ P then 1 else 0) := by
  refine (M.valid_iff _).mpr (fun z => ?_)
  obtain ⟨p,⟨hp,hc⟩,hu⟩ := hP z
  obtain ⟨i,rfl⟩ := (covers_iff assembly bars p z).mp hc
  refine ⟨i,by simp [hp],fun j hj => M.anchor_inj z (hu _ ⟨?_,?_⟩)⟩
  · simpa using hj
  · exact (covers_iff assembly bars _ _).mpr ⟨j,rfl⟩

theorem pair_iff (assembly : Assembled M L S) (bars : ∀ a, HasBars (M.U a) (L a) d) :
    PairTiles S (M.m*d) ↔ ∃ X, M.Valid X := by
  classical
  constructor
  · rintro ⟨P,hP⟩
    exact ⟨_,valid_of_pair assembly bars P hP⟩
  · rintro ⟨X,hX⟩
    refine ⟨{p | X p = 1},fun z => ?_⟩
    obtain ⟨i,hi,hu⟩ := (M.valid_iff X).mp hX z
    refine ⟨M.anchor z i,⟨hi,(covers_iff assembly bars _ _).mpr ⟨i,rfl⟩⟩,?_⟩
    rintro p ⟨hp,hc⟩
    obtain ⟨j,rfl⟩ := (covers_iff assembly bars _ _).mp hc
    exact congrArg _ (hu j hp)

/-- Combining geometric packing, orientation normalization and all the
simultaneous equations, conditional on the finite mask data. -/
theorem one_tile (assembly : Assembled M L S) (bars : ∀ a, HasBars (M.U a) (L a) d)
    (symmetry : Invariant S) :
    Tiles (triple S (M.m*d)) ↔ ∃ Z, M.Common Z :=
  (triple_iff symmetry _).trans ((pair_iff assembly bars).trans M.packing_iff)

end Mask
end QuarterTurns.Square
