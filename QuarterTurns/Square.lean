import QuarterTurns.Packing
import QuarterTurns.Geometry
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Constructions

/-! The packing argument on the integer lattice, using a finite list
of coset representatives tagged by two-orientation offset tables. -/
namespace QuarterTurns.Square
open Function
variable {A : Type} [Fintype A]

def Aligned (m : ℤ) (x y : Cell) := ∃ u : Cell, x = y + m • u

variable {m : ℤ} {x y z : Cell}

theorem Aligned.symm (h : Aligned m x y) : Aligned m y x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨-u,by simp⟩

theorem Aligned.trans (h : Aligned m x y) (k : Aligned m y z) : Aligned m x z := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨v+u,by rw [smul_add,add_assoc]⟩

def Near (m : ℤ) (x y : Cell) : Prop :=
  -m ≤ x.1-y.1 ∧ x.1-y.1 ≤ m ∧ -m ≤ x.2-y.2 ∧ x.2-y.2 ≤ m

abbrev Table := Finset (Bool × Cell)
abbrev Config := (Bool × Cell) → Fin 2

def count (U : Table) (m : ℤ) (X : Config) (z : Cell) : ℤ :=
  ∑ p ∈ U, ((X (p.1,z-m • p.2)).val : ℤ)

theorem count_nonneg (U : Table) (m : ℤ) (X : Config) (z : Cell) : 0 ≤ count U m X z :=
  Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _

theorem count_cont (U : Table) (m : ℤ) (z : Cell) :
    Continuous (fun X => count U m X z) := by
  apply continuous_finsetSum
  intro p _
  exact (continuous_of_discreteTopology (f := fun b : Fin 2 => (b.val : ℤ))).comp
    (continuous_apply _)

/-- The finite data used by the packing proof. Table equality means the
two representatives encode the same simultaneous equation. -/
structure Mask (A : Type) where
  m : ℤ
  pos : 0 < m
  W : A → Cell
  Q : A → Cell
  U : A → Table
  fundamental : Bijective (fun p : A × Cell => W p.1 + m • p.2)
  inside : ∀ a, 0 ≤ (Q a).1 ∧ (Q a).1 < m ∧ 0 ≤ (Q a).2 ∧ (Q a).2 < m
  qinj : Injective Q
  diff : ∀ a x y, Near m x y → ¬ Aligned m x y →
    ∃ b c, U b = U a ∧ U c = U a ∧ x + W b = y + W c
  both : ∀ a k, ∃ p, (k,p) ∈ U a

namespace Mask
variable (M : Mask A)

def Valid (X : Config) := ∀ z, ∑ a, count (M.U a) M.m X (z-M.W a) = 1

theorem compact : IsCompact {X | M.Valid X} := by
  apply IsClosed.isCompact
  unfold Valid
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq
    (continuous_finsetSum _ fun _ _ => count_cont _ _ _) continuous_const

theorem translate (X : Config) (h : M.Valid X) (t : Cell) :
    ∃ Y, M.Valid Y ∧ ∀ a z, count (M.U a) M.m Y z = count (M.U a) M.m X (t+z) := by
  let Y : Config := fun p => X (p.1,t+p.2)
  have he (a : A) (z : Cell) : count (M.U a) M.m Y z = count (M.U a) M.m X (t+z) := by
    simp [count,Y,add_sub_assoc]
  refine ⟨Y,fun z => ?_,he⟩
  simp_rw [he, ← add_sub_assoc]
  exact h _

variable {M} {X : Config}

theorem Valid.bound (h : M.Valid X) (a : A) (x : Cell) :
    count (M.U a) M.m X x ≤ 1 := by
  have he := Finset.single_le_sum (f := fun b => count (M.U b) M.m X (x+M.W a-M.W b))
    (fun _ _ => count_nonneg _ _ _ _) (Finset.mem_univ a)
  rwa [h,add_sub_cancel_right] at he

theorem Valid.separation (h : M.Valid X) (a : A) (hn : Near M.m x y)
    (hx : 0 < count (M.U a) M.m X x) (hy : 0 < count (M.U a) M.m X y) :
    Aligned M.m x y := by
  classical
  by_contra hal
  obtain ⟨b,c,hb,hc,e⟩ := M.diff a x y hn hal
  have hbc : b ≠ c := by
    rintro rfl
    exact hal ⟨0, by simpa using add_right_cancel e⟩
  let z := x + M.W b
  let f (i : A) := count (M.U i) M.m X (z-M.W i)
  have le : ∑ i ∈ ({b,c} : Finset A), f i ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => count_nonneg _ _ _ _)
  have lb : 0 < f b := by simpa [f,z,hb] using hx
  have lc : 0 < f c := by unfold f z; rw [e,hc,add_sub_cancel_right]; exact hy
  rw [Finset.sum_pair hbc, show ∑ i, f i = 1 from h z] at le
  omega

theorem small_eq {m : ℤ} {a b : Cell}
    (h : Aligned m a b) (near : Near (m-1) a b) : a = b := by
  obtain ⟨⟨u,v⟩,rfl⟩ := h
  simp [Near] at near
  have small (i : ℤ) (lo : -(m-1) ≤ m*i) (hi : m*i ≤ m-1) : i = 0 := by
    have hm : 0 < m := by omega
    by_cases h : i > 0
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) hm.le
      omega
    by_cases h' : i < 0
    · have := mul_le_mul_of_nonneg_left (show i ≤ -1 by omega) hm.le
      omega
    omega
  have hu := small u (by omega) (by omega)
  have hv := small v (by omega) (by omega)
  simp [hu,hv,Prod.ext_iff]

theorem Valid.pack (h : M.Valid X) (a : A) (z : Cell) :
    ∑ b, count (M.U a) M.m X (z - M.Q b) ≤ 1 := by
  classical
  by_cases ex : ∃ b, 0 < count (M.U a) M.m X (z-M.Q b)
  · obtain ⟨b,hb⟩ := ex
    rw [Finset.sum_eq_single b]
    · exact h.bound _ _
    · intro c _ hcb
      by_contra hn
      have hc := (count_nonneg _ _ _ _).lt_of_ne (Ne.symm hn)
      have hi := M.inside c
      have hj := M.inside b
      have near : Near (M.m-1) (z-M.Q c) (z-M.Q b) := by
        simp only [Near, Prod.fst_sub, Prod.snd_sub]; omega
      have he := h.separation a (by unfold Near at *; omega) hc hb
      exact hcb (M.qinj (sub_right_inj.mp (small_eq he near)))
    · simp
  · push Not at ex
    exact (Finset.sum_nonpos (fun b _ => ex b)).trans (by decide)

theorem Valid.fill (h : M.Valid X) :
    ∃ Y, M.Valid Y ∧ ∀ a z, ∑ b, count (M.U a) M.m Y (z-M.Q b) = 1 :=
  Packing.fill _ M.compact M.W M.Q (fun Y a => count (M.U a) M.m Y)
    (fun _ _ => count_cont _ _ _) X (M.translate X h)
    (fun a z => ⟨count_nonneg _ _ _ _, h.bound a z⟩) h h.pack


private theorem path {P : Cell → Prop} (x : Cell) (start : P x)
    (step : ∀ a b, Near 1 a b → P a → P b) (y : Cell) : P y := by
  have row : P (y.1,x.2) := by
    induction y.1 using Int.inductionOn' (b := x.1) with
    | zero => exact start
    | succ k _ ih => exact step _ _ (by simp only [Near]; omega) ih
    | pred k _ ih => exact step _ _ (by simp only [Near]; omega) ih
  change P (y.1,y.2)
  induction y.2 using Int.inductionOn' (b := x.2) with
  | zero => exact row
  | succ k _ ih => exact step _ _ (by simp only [Near]; omega) ih
  | pred k _ ih => exact step _ _ (by simp only [Near]; omega) ih

theorem Valid.coset (h : M.Valid X) (a : A)
    (full : ∀ z, ∑ b, count (M.U a) M.m X (z-M.Q b) = 1)
    (hx : 0 < count (M.U a) M.m X x)
    (hy : 0 < count (M.U a) M.m X y) : Aligned M.m x y := by
  have existsQ (z : Cell) : ∃ b, 0 < count (M.U a) M.m X (z-M.Q b) := by
    by_contra! hn
    have := Finset.sum_nonpos (s := Finset.univ) (fun b _ => hn b)
    rw [full] at this
    omega
  choose q hq using existsQ
  have hit (z : Cell) (hz : 0 < count (M.U a) M.m X z) :
      Aligned M.m z (z-M.Q (q z)) := by
    have := M.inside (q z)
    apply h.separation a _ hz (hq z)
    simp only [Near, Prod.fst_sub, Prod.snd_sub]
    omega
  have lane : ∀ z, Aligned M.m x (z-M.Q (q z)) := by
    refine path (P := fun t => Aligned M.m x (t-M.Q (q t))) x (hit x hx) ?_
    intro u v hn hu
    apply hu.trans
    have h₁ := M.inside (q u)
    have h₂ := M.inside (q v)
    apply h.separation a _ (hq u) (hq v)
    simp only [Near,Prod.fst_sub,Prod.snd_sub] at hn ⊢
    omega
  exact (lane y).trans (hit y hy).symm

theorem Valid.saturate (h : M.Valid X) (a : A)
    (full : ∀ z, ∑ b, count (M.U a) M.m X (z-M.Q b) = 1)
    (hx : 0 < count (M.U a) M.m X x) (hy : Aligned M.m y x) :
    count (M.U a) M.m X y = 1 := by
  have hq : ∃ b, 0 < count (M.U a) M.m X (y-M.Q b) := by
    by_contra! hn
    have := Finset.sum_nonpos (s := Finset.univ) (fun b _ => hn b)
    rw [full] at this
    omega
  obtain ⟨b,hb⟩ := hq
  have he := hy.trans (h.coset a full hx hb)
  have := M.inside b
  have hn : Near (M.m-1) y (y-M.Q b) := by
    simp only [Near,Prod.fst_sub,Prod.snd_sub]; omega
  rw [← small_eq he hn] at hb
  have := h.bound a y
  omega

variable (M)

def Common (Z : Config) := ∀ a z, count (M.U a) 1 Z z = 1

/-- All tables use both kinds of anchors, so a single occupied anchor
pins down the phase simultaneously in every square packing. -/
theorem extract (Y : Config) (hy : M.Valid Y)
    (full : ∀ a z, ∑ b, count (M.U a) M.m Y (z-M.Q b) = 1) :
    ∃ y : Cell, M.Common (fun p => Y (p.1,y+M.m • p.2)) := by
  have ex : ∃ p, Y p ≠ 0 := by
    by_contra! hn
    have hh := hy 0
    simp [count,hn] at hh
  obtain ⟨⟨k,y⟩,hp⟩ := ex
  refine ⟨y, fun a z => ?_⟩
  obtain ⟨u,hu⟩ := M.both a k
  have hx : 0 < count (M.U a) M.m Y (y + M.m • u) := by
    have hb := Finset.single_le_sum (f := fun p : Bool × Cell =>
      ((Y (p.1,y + M.m • u - M.m • p.2)).val : ℤ))
      (fun _ _ => Int.natCast_nonneg _) hu
    apply lt_of_lt_of_le _ hb
    simp only [add_sub_cancel_right]
    have hn : (Y (k,y)).val ≠ 0 := fun he => hp (Fin.ext he)
    omega
  have hal : Aligned M.m (y + M.m • z) (y + M.m • u) :=
    ⟨z-u,by rw [smul_sub]; abel⟩
  refine Eq.trans ?_ (hy.saturate a (full a) hx hal)
  unfold count
  apply Finset.sum_congr rfl
  intro p _
  simp [smul_sub,add_sub_assoc]

theorem decode (X : Config) (h : M.Valid X) : ∃ Z, M.Common Z := by
  obtain ⟨Y,hy,full⟩ := h.fill
  obtain ⟨_,hz⟩ := M.extract Y hy full
  exact ⟨_,hz⟩

/-- The forward direction uses only anchors on the scaled lattice. -/
theorem encode (Z : Config) (h : M.Common Z) : ∃ X, M.Valid X := by
  classical
  let X : Config := fun p => if e : ∃ u : Cell, p.2 = M.m • u then
    Z (p.1,Classical.choose e) else 0
  have onGrid (b : Bool) (a : A) (z : Cell) : X (b,M.m • z) = Z (b,z) := by
    have e : ∃ u : Cell, M.m • z = M.m • u := ⟨z,rfl⟩
    unfold X
    rw [dite_eq_left e]
    have eq : (a,z) = (a,Classical.choose e) :=
      M.fundamental.1 (congrArg (M.W a + ·) (Classical.choose_spec e))
    rw [← (Prod.mk.inj eq).2]
  refine ⟨X,fun x => ?_⟩
  obtain ⟨⟨a,z⟩,he⟩ := M.fundamental.2 x
  change M.W a + M.m • z = x at he
  subst x
  rw [Finset.sum_eq_single a]
  · refine Eq.trans ?_ (h a z)
    apply Finset.sum_congr rfl
    intro p _
    simp only [add_sub_cancel_left, ← smul_sub,one_smul,onGrid _ a]
  · intro b _ hba
    apply Finset.sum_eq_zero
    intro p _
    have hn : ¬ ∃ u : Cell, M.W a + M.m • z - M.W b - M.m • p.2 = M.m • u := by
      rintro ⟨u,hu⟩
      have hh : M.W b + M.m • (u+p.2) = M.W a + M.m • z := by
        rw [smul_add,← hu]; abel
      exact hba (Prod.mk.inj (M.fundamental.1 (a₁ := (b,u+p.2)) (a₂ := (a,z)) hh)).1
    simp only [X,dite_eq_right hn]
    rfl
  · simp

theorem packing_iff : (∃ X, M.Valid X) ↔ ∃ Z, M.Common Z :=
  ⟨fun ⟨X,h⟩ => M.decode X h, fun ⟨Z,h⟩ => M.encode Z h⟩

end Mask

end QuarterTurns.Square
