import QuarterTurns.Enlarged

/-! CRT products for the circuit background. Rescaling each side by
the other side's spacing keeps both prescribed actions on bar planes. -/
namespace QuarterTurns.Layers.Layer
open Function Square Rotation

variable {G A B H G' A' B' H' : Type} [AddCommGroup G] [AddCommGroup G']
    (L : Layer G A B H) (R : Layer G' A' B' H') (cop : L.m.Coprime R.m)

theorem step_coprime : L.m.Coprime R.m → L.d.Coprime R.d :=
  fun h => (h.of_dvd_left L.multiple).of_dvd_right R.multiple

def join (cop : L.m.Coprime R.m) : Layer (G × G') (A × A') (B × B') (H × H') :=
  (L.scaled (cop.symm.of_dvd_left R.multiple)).prod
    (R.scaled (cop.of_dvd_left L.multiple)) cop (step_coprime L R cop)

theorem join_step (z : Cell) :
    (L.join R cop).π (((L.join R cop).d : ℤ) • z) =
      (L.π ((L.d : ℤ) • z),R.π ((R.d : ℤ) • z)) := by
  change ((L.scaled (cop.symm.of_dvd_left R.multiple)).π (((L.d*R.d : ℕ) : ℤ) • z),
    (R.scaled (cop.of_dvd_left L.multiple)).π (((L.d*R.d : ℕ) : ℤ) • z)) = _
  rw [Nat.cast_mul,mul_smul,smul_comm (L.d : ℤ) (R.d : ℤ),scaled_step,
    smul_comm (R.d : ℤ) (L.d : ℤ),scaled_step]

theorem join_turn (z : G × G') :
    (L.join R cop).turn z = (L.turn z.1,R.turn z.2) := by
  unfold join
  erw [turn_prod (F := L.scaled (cop.symm.of_dvd_left R.multiple))
    (R := R.scaled (cop.of_dvd_left L.multiple))]
  rw [scaled_turn,scaled_turn]

theorem join_stable (h : L.Stable) (k : R.Stable) : (L.join R cop).Stable := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := k
  refine ⟨(v,w),?_⟩
  rintro ⟨b,c⟩
  obtain ⟨i,hi⟩ := hv b
  obtain ⟨j,hj⟩ := hw c
  exact ⟨(i,j),(join_turn _ _ _ _).trans (Prod.ext hi hj)⟩

noncomputable def spinEquiv : G ≃+ G where
  toFun := L.turn
  invFun x := L.turn (L.turn (L.turn x))
  left_inv := turn_cycle L
  right_inv := turn_cycle L
  map_add' := turn_add

section
variable {I : Type} [Fintype I] {U X Y Z : I → Type} [∀ i, AddCommGroup (U i)]
    (F : ∀ i, Layer (U i) (X i) (Y i) (Z i))
    (distinct : Pairwise (fun i j => (F i).m.Coprime (F j).m))
    (full : ∀ i, (F i).d = (F i).m)

def maps : Cell →+ (∀ i, U i) where
  toFun z i := (F i).π z
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

include distinct in
theorem maps_same (x y : Cell) :
    maps F x = maps F y ↔ Aligned ((∏ i, (F i).m : ℕ) : ℤ) x y := by
  rw [aligned_product _ distinct,funext_iff]
  simp only [maps,AddMonoidHom.coe_mk,ZeroHom.coe_mk,same,Finset.mem_univ,true_implies]

/-- Every auxiliary layer has full spacing. Hence every auxiliary
input stays fixed throughout a bar plane. -/
def auxiliaries (distinct : Pairwise (fun i j => (F i).m.Coprime (F j).m))
    (full : ∀ i, (F i).d = (F i).m) :
    Layer (∀ i, U i) (∀ i, X i) (∀ i, Y i) (∀ i, Z i) where
  m := ∏ i, (F i).m
  d := ∏ i, (F i).m
  pos := Finset.prod_pos fun i _ => (full i) ▸ (F i).pos
  π := maps F
  onto := by
    intro v
    choose z hz using fun i => (F i).onto (v i)
    obtain ⟨x,hx⟩ := many _ distinct Finset.univ z
    exact ⟨x,funext fun i => ((F i).same _ _).mpr (hx i (Finset.mem_univ _)) |>.trans (hz i)⟩
  same := maps_same F distinct
  label z i := (F i).label (z i)
  coset := by
    intro x y
    rw [aligned_product _ distinct,funext_iff]
    simp only [maps,AddMonoidHom.coe_mk,ZeroHom.coe_mk,coset,full,Finset.mem_univ,true_implies]
  target a i := (F i).target (a i)
  offset b i := (F i).offset (b i)
  transversal := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ eq
      have h (i) : (a i,b i) = (c i,d i) := (F i).transversal.1 (congrFun eq i)
      exact Prod.ext (funext fun i => (Prod.mk.inj (h i)).1) (funext fun i => (Prod.mk.inj (h i)).2)
    · intro z
      choose p hp using fun i => (F i).transversal.2 (z i)
      exact ⟨(fun i => (p i).1,fun i => (p i).2),funext hp⟩

theorem aux_turn (z : ∀ i, U i) (i : I) :
    (auxiliaries F distinct full).turn z i = (F i).turn (z i) := by
  obtain ⟨x,rfl⟩ := (auxiliaries F distinct full).onto z
  rw [← commutes]
  exact (F i).commutes x

theorem aux_stable (h : ∀ i, (F i).Stable) : (auxiliaries F distinct full).Stable := by
  choose v hv using h
  refine ⟨v,fun b => ?_⟩
  choose c hc using fun i => hv i (b i)
  exact ⟨c,funext fun i => (aux_turn F distinct full _ i).trans (hc i)⟩

end
end QuarterTurns.Layers.Layer
