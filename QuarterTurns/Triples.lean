import QuarterTurns.Move
import QuarterTurns.Order
import QuarterTurns.Runs

/-! A selected set of columns assembled from separated triples admits
horizontal bars in the selected columns and vertical bars everywhere else.
No periodicity of the colours is required. -/
namespace QuarterTurns.Triples
open Function Read Lift QuarterTurns.Order
variable {S T : ℤ → Prop} {p N : ℕ} {Y : Type}

def atIndex (x : ℤ) (j : Fin 3) := x + (j.val : ℤ) - 1

structure Layout (S T : ℤ → Prop) : Prop where
  cover : ∀ x, S x ↔ ∃ i j, T i ∧ atIndex i j = x
  unique : ∀ i j k l, T i → T k → atIndex i j = atIndex k l → i = k ∧ j = l

def bars (S T : ℤ → Prop) : Set (Bool × Cell) :=
  {z | if z.1 then ¬ S z.2.1 ∧ z.2.2 % 3 = 1 else T z.2.1}

theorem separated {h : ZMod p} (hp : 3 ≤ p) (e : ∀ x, T x → (x : ZMod p) = h)
    (i : ℤ) (j : Fin 3) (k : ℤ) (l : Fin 3)
    (a : T i) (b : T k) (eq : atIndex i j = atIndex k l) : i = k ∧ j = l := by
  have he : (i : ZMod p) = (k : ZMod p) := (e _ a).trans (e _ b).symm
  have mod := (ZMod.intCast_eq_intCast_iff i k p).mp he
  have hm := Int.modEq_iff_dvd.mp mod
  obtain ⟨z,hz⟩ := hm
  unfold atIndex at eq
  have same : i = k := by
    rcases lt_trichotomy z 0 with neg|rfl|pos
    · have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.natCast_nonneg p)
      rw [mul_neg_one] at this
      omega
    · simp at hz; omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.natCast_nonneg p)
      rw [mul_one] at this
      omega
  exact ⟨same,Fin.ext (by omega)⟩

theorem vertical (y : ℤ) : ∃ k j, k % 3 = 1 ∧ atIndex k j = y :=
  ⟨y - y%3 + 1,⟨(y%3).toNat,by omega⟩,by omega,by unfold atIndex; simp; omega⟩

theorem at_h (x y : ℤ) (j : Fin 3) :
    barPoint 1 (false,x,y) j = (atIndex x j,y) := by
  simp [barPoint,atIndex,Prod.ext_iff]; omega

theorem at_v (x y : ℤ) (j : Fin 3) :
    barPoint 1 (true,x,y) j = (x,atIndex y j) := by
  simp [barPoint,atIndex,Prod.ext_iff]; omega

namespace Layout
variable (h : Layout S T)
include h

theorem selected {x : ℤ} (hx : T x) (j : Fin 3) : S (atIndex x j) :=
  (h.cover _).mpr ⟨x,j,hx,rfl⟩

theorem tile : Bijective (points 1 (bars S T)) := by
  constructor
  · rintro ⟨⟨⟨b,x,y⟩,hx⟩,j⟩ ⟨⟨⟨c,u,v⟩,hu⟩,l⟩ e
    cases b <;> cases c <;> simp only [bars,Set.mem_ofPred_eq,Bool.false_eq_true,
      ite_false,ite_true,points,at_h,at_v,Prod.mk.injEq] at hx hu e ⊢
    · obtain ⟨rfl,rfl⟩ := h.unique _ _ _ _ hx hu e.1
      simp [e.2]
    · exact (hu.1 (e.1 ▸ h.selected hx j)).elim
    · exact (hx.1 (e.1.symm ▸ h.selected hu l)).elim
    · unfold atIndex at e
      have jy : y = v := by omega
      have jj : j = l := Fin.ext (by omega)
      simp [jy,jj,e.1]
  · rintro ⟨x,y⟩
    by_cases hx : S x
    · obtain ⟨i,j,hi,rfl⟩ := (h.cover _).mp hx
      exact ⟨(⟨(false,i,y),hi⟩,j),at_h _ _ _⟩
    · obtain ⟨k,j,hk,rfl⟩ := vertical y
      exact ⟨(⟨(true,x,k),show ¬ S x ∧ k % 3 = 1 from ⟨hx,hk⟩⟩,j),at_v _ _ _⟩

theorem respects (f : Cell → Y)
    (inside : ∀ x u y, S x → S u → f (x,y) = f (u,y))
    (outside : ∀ x y v, ¬ S x → f (x,y) = f (x,v)) : Respects f (bars S T) := by
  refine ⟨h.tile,?_⟩
  rintro ⟨b,x,y⟩ hx j
  cases b
  · rw [at_h]
    exact inside _ _ _ (h.selected hx j) (by simpa [atIndex] using h.selected hx 1)
  · rw [at_v]
    exact outside _ _ _ (show ¬ S x ∧ y % 3 = 1 from hx).1

end Layout
theorem cover_iff (x : ℤ) :
    (∃ i j, T i ∧ atIndex i j = x) ↔ T (x+1) ∨ T x ∨ T (x-1) := by
  constructor
  · rintro ⟨i,j,hi,rfl⟩
    fin_cases j <;> simp [atIndex,hi]
    exact Or.inr (Or.inr (by rwa [show i+2-1-1 = i by omega]))
  · rintro (a|a|a)
    · exact ⟨x+1,0,a,by simp [atIndex]⟩
    · exact ⟨x,1,a,by simp [atIndex]⟩
    · exact ⟨x-1,2,a,by simp [atIndex]; omega⟩

variable [Fact p.Prime]
theorem interval (hp : 3 ≤ p) (h : ZMod p) :
    Layout (fun x => Member h (x : ZMod p)) (fun x => (x : ZMod p) = h) where
  cover := by
    intro x
    rw [cover_iff]
    simp only [Int.cast_add,Int.cast_sub,Int.cast_one,Member]
    rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add]
  unique := separated hp (fun _ hx => hx)

theorem marked_interval [NeZero N] (hp : 3 ≤ p) (t : ZMod N) :
    Layout (marked (Equiv.refl (ZMod p)) id t)
      (fun x => (x : ZMod p) = 1 ∧ (x : ZMod N) = t + 1) where
  cover := by
    intro x
    rw [cover_iff]
    simp only [marked,Equiv.refl_apply,id_eq,Int.cast_add,Int.cast_sub,Int.cast_one,
      add_left_inj,add_eq_right,sub_eq_iff_eq_add,one_add_one_eq_two,add_assoc]
  unique := separated hp (fun _ hx => hx.1)

end QuarterTurns.Triples
