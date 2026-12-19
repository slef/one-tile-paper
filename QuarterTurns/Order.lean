import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Recovering the cyclic order from overlapping windows, §5. -/
namespace QuarterTurns.Order
open Function
variable {p : ℕ} [Fact p.Prime]

def Member (m x : ZMod p) := x = m-1 ∨ x = m ∨ x = m+1

def Adj (x y : ZMod p) := y = x+1 ∨ y = x-1

theorem midpoint {m x y : ZMod p} (hx : Member m x) (hy : Member m y)
    (diff : x ≠ y) (far : ¬ Adj x y) : 2*m = x+y := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact (diff rfl).elim | exact (far (Or.inl (by ring1))).elim |
      exact (far (Or.inr (by ring1))).elim | ring

private theorem nonzero (n : ℕ) (h : 0 < n) (hp : n < p) : (n : ZMod p) ≠ 0 :=
  fun he => (not_le.mpr hp) (Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff n p).mp he))

/-- The selected positions for each three consecutive values form a
cyclic interval of length three. -/
def Windows (P : Equiv.Perm (ZMod p)) : Prop :=
  ∀ h, ∃ m, ∀ x, Member m x ↔ Member h (P x)

theorem neighbors (hp : 3 < p) (P : Equiv.Perm (ZMod p)) (win : Windows P)
    (x : ZMod p) : Adj (P.symm x) (P.symm (x+1)) := by
  obtain ⟨m,hm⟩ := win x
  obtain ⟨n,hn⟩ := win (x+1)
  have two : (2 : ZMod p) ≠ 0 := by simpa using nonzero 2 (by decide) (by omega : 2 < p)
  have three : (3 : ZMod p) ≠ 0 := by simpa using nonzero 3 (by decide) hp
  have diff : P.symm x ≠ P.symm (x+1) := by simp
  by_contra far
  have em := midpoint ((hm _).mpr (by rw [P.apply_symm_apply]; exact Or.inr (Or.inl rfl)))
    ((hm _).mpr (by rw [P.apply_symm_apply]; exact Or.inr (Or.inr rfl))) diff far
  have en := midpoint ((hn _).mpr (by rw [P.apply_symm_apply]; exact Or.inl (by ring)))
    ((hn _).mpr (by rw [P.apply_symm_apply]; exact Or.inr (Or.inl rfl))) diff far
  have eq := mul_left_cancel₀ two (em.trans en.symm)
  subst n
  have hm' : Member m (P.symm (x-1)) := (hm _).mpr (by simp [Member])
  have hn' := (hn _).mp hm'
  rw [P.apply_symm_apply] at hn'
  rcases hn' with h|h|h
  · apply one_ne_zero (α := ZMod p)
    calc
      _ = (x+1-1) - (x-1) := by ring
      _ = 0 := by rw [h]; ring
  · apply two
    calc
      _ = (x+1) - (x-1) := by ring
      _ = 0 := by rw [h]; ring
  · apply three
    calc
      _ = (x+1+1) - (x-1) := by ring
      _ = 0 := by rw [h]; ring

theorem affine (hp : 3 < p) (P : Equiv.Perm (ZMod p)) (win : Windows P) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ x, P x = ε*x + P 0 := by
  have two : (2 : ZMod p) ≠ 0 := by simpa using nonzero 2 (by decide) (by omega : 2 < p)
  have step (x : ZMod p) :
      P.symm (x+1+1) - P.symm (x+1) = P.symm (x+1) - P.symm x := by
    have ne : P.symm (x+1+1) ≠ P.symm x := by
      intro he
      apply two
      calc
        _ = (x+1+1)-x := by ring
        _ = 0 := by rw [P.symm.injective he,sub_self]
    rcases neighbors hp P win (x+1) with h|h <;> rcases neighbors hp P win x with e|e <;>
      rw [h,e] at ne ⊢ <;> first | exact (ne (by ring1)).elim | ring
  let ε := P.symm (0+1) - P.symm 0
  have sign : ε = 1 ∨ ε = -1 := by
    unfold ε
    rcases neighbors hp P win 0 with h|h
    · left; rw [h]; ring
    · right; rw [h]; ring
  have diff (x : ZMod p) : P.symm (x+1) - P.symm x = ε := by
    have hx := (ZMod.natCast_zmod_val x).symm
    rw [hx]
    generalize x.val = n
    induction n with
    | zero => simp [ε]
    | succ n ih => rw [Nat.cast_succ,step,ih]
  have inv (x : ZMod p) : P.symm x = ε*x + P.symm 0 := by
    rw [← ZMod.natCast_zmod_val x]
    generalize x.val = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,sub_eq_iff_eq_add.mp (diff _),ih]; ring
  refine ⟨ε,sign,fun x => ?_⟩
  have he := inv (P x)
  have hz := inv (P 0)
  rw [P.symm_apply_apply] at he hz
  have hsub : x = ε * (P x - P 0) := by
    calc
      _ = (ε * P x + P.symm 0) - (ε * P 0 + P.symm 0) := by rw [← he,← hz, sub_zero]
      _ = _ := by ring
  calc
    _ = ε * (ε * (P x - P 0)) + P 0 := by rcases sign with h|h <;> rw [h] <;> ring
    _ = _ := by rw [← hsub]


def Runs (s : ℤ → Prop) : Prop :=
  ∀ x, s x → ∃ i, i-1 ≤ x ∧ x ≤ i+1 ∧ s (i-1) ∧ s i ∧ s (i+1)

private def interval (h : ZMod p) : Finset (ZMod p) := {h-1,h,h+1}

private theorem size (hp : 3 < p) (h : ZMod p) : (interval h).card = 3 := by
  have two : (2 : ZMod p) ≠ 0 := by simpa using nonzero 2 (by decide) (by omega : 2 < p)
  have diff : h-1 ≠ h+1 := by
    intro he
    apply two
    calc
      _ = (h+1)-(h-1) := by ring
      _ = 0 := by rw [he,sub_self]
  have hn : h-1 ∉ ({h,h+1} : Finset (ZMod p)) := by simp [diff]
  unfold interval
  rw [Finset.card_insert_of_notMem hn,Finset.card_pair (by simp)]

theorem of_runs (hp : 3 < p) (P : Equiv.Perm (ZMod p))
    (h : ∀ t, Runs (fun i => Member t (P (i : ZMod p)))) : Windows P := by
  intro t
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective (P.symm t)
  obtain ⟨m,_,_,hl,hm,hr⟩ := h t x (by dsimp; rw [hx,P.apply_symm_apply]; exact Or.inr (Or.inl rfl))
  simp only [Int.cast_sub,Int.cast_add,Int.cast_one] at hl hr
  have sub : (interval (m : ZMod p)).image P ⊆ interval t := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    simp only [interval, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl|rfl|rfl
    · exact hl
    · exact hm
    · exact hr
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ P.injective, size hp, size hp])
  refine ⟨m,fun u => ?_⟩
  have mem (a b : ZMod p) : Member a b ↔ b ∈ interval a := by simp [Member,interval]
  rw [mem,mem,← eq]
  simp

private theorem next {s : ℤ → Prop} (h : Runs s) {i : ℤ} (hi : s i) :
    s (i-1) ∨ s (i+1) := by
  obtain ⟨m,hl,hr,ha,hb,_⟩ := h i hi
  by_cases hm : m = i
  · exact Or.inl (hm ▸ ha)
  rcases (show i-1 = m ∨ i+1 = m by omega) with e|e
  · left; rwa [e]
  · right; rwa [e]

variable {N : ℕ} [NeZero N]

def marked (P : Equiv.Perm (ZMod p)) (X : ZMod N → ZMod N) (t : ZMod N) (i : ℤ) :=
  (P (i : ZMod p) = 0 ∧ X i = t) ∨ (P (i : ZMod p) = 1 ∧ X i = t+1) ∨
    (P (i : ZMod p) = 2 ∧ X i = t+2)

/-- Recover both coordinate maps with the same sign. The only hypotheses
about the tilings are the run conditions supplied by the column tests. -/
theorem recover (hp : 3 < p) (co : N.Coprime p)
    (P : Equiv.Perm (ZMod p)) (X : ZMod N → ZMod N)
    (first : ∀ h, Runs (fun i => Member h (P (i : ZMod p))))
    (second : ∀ h, Runs (marked P X h)) :
    ((∀ x, P x = x + P 0) ∧ ∀ x, X x = x + X 0) ∨
    ((∀ x, P x = -x + P 0) ∧ ∀ x, X x = -x + X 0) := by
  have two : (2 : ZMod p) ≠ 0 := by simpa using nonzero 2 (by decide) (by omega : 2 < p)
  have three : (3 : ZMod p) ≠ 0 := by simpa using nonzero 3 (by decide) hp
  have n1 : (-1 : ZMod p) ≠ 1 := fun h =>
    two (by calc
      _ = 1 - (-1 : ZMod p) := by ring
      _ = 0 := by rw [h,sub_self])
  have n2 : (-1 : ZMod p) ≠ 2 := fun h =>
    three (by calc
      _ = 2 - (-1 : ZMod p) := by ring
      _ = 0 := by rw [h,sub_self])
  have one2 : (1 : ZMod p) ≠ 2 := by
    intro e
    have e' : (1 : ZMod p) + 1 = 1 := by rw [one_add_one_eq_two,← e]
    simp at e'
  obtain ⟨ε,sign,aff⟩ := affine hp P (of_runs hp P first)
  have step (x : ZMod N) :
      (ε = 1 ∧ X (x+1) = X x+1) ∨ (ε = -1 ∧ X (x-1) = X x+1) := by
    obtain ⟨k,hk,hp'⟩ := Nat.chineseRemainder co x.val (P.symm 0).val
    let i := (k : ℤ)
    have hx : (i : ZMod N) = x := by
      simpa [i] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk
    have h0 : P (i : ZMod p) = 0 := by
      have ei : (i : ZMod p) = P.symm 0 := by
        simpa [i] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hp'
      rw [ei,P.apply_symm_apply]
    have hn := next (second (X x)) (i := i) (Or.inl ⟨h0,congrArg X hx⟩)
    have left : P ((i-1 : ℤ) : ZMod p) = -ε := by
      rw [Int.cast_sub,Int.cast_one,aff, mul_sub,mul_one]
      rw [aff] at h0
      calc
        _ = (ε * i + P 0) - ε := by ring
        _ = _ := by rw [h0,zero_sub]
    have right : P ((i+1 : ℤ) : ZMod p) = ε := by
      rw [Int.cast_add,Int.cast_one,aff, mul_add,mul_one]
      rw [aff] at h0
      calc
        _ = (ε * i + P 0) + ε := by ring
        _ = _ := by rw [h0,zero_add]
    unfold marked at hn
    rw [left,right] at hn
    rcases sign with e|e
    · left; exact ⟨e,by simpa [e,n1,n2,one2,hx] using hn⟩
    · right; exact ⟨e,by simpa [e,n1,n2,one2,hx] using hn⟩
  rcases sign with e|e
  · left
    refine ⟨fun x => by rw [aff,e,one_mul],fun x => ?_⟩
    have inc (z) := ((step z).resolve_right (fun he => n1 (he.1.symm.trans e))).2
    rw [← ZMod.natCast_zmod_val x]
    generalize x.val = k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,inc,ih]; ring
  · right
    refine ⟨fun x => by rw [aff,e,neg_one_mul],fun x => ?_⟩
    have dec (z) := ((step z).resolve_left (fun he => n1 (e.symm.trans he.1))).2
    rw [← ZMod.natCast_zmod_val x]
    generalize x.val = k
    induction k with
    | zero => simp
    | succ k ih =>
      have he := dec ((k : ZMod N)+1)
      rw [add_sub_cancel_right,ih] at he
      rw [Nat.cast_succ,eq_sub_of_add_eq he.symm]
      ring

end QuarterTurns.Order
