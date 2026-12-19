import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Section 3. The cyclic exclusion test, including the direction used to
guard a test in one coordinate frame. Each K i parametrizes the allowed
changes to one input with the other inputs held fixed. -/
namespace QuarterTurns.Frame
open Function

variable {ι : Type} {K P : ι → Type} [∀ i, AddCommGroup (P i)]

def Active {X Y : Type} (c : X → Y) : Prop := ∃ x y, c x ≠ c y

def test (prev : ι → ι) (c : ∀ i, K i → P i) (f : ∀ i, P (prev i) → K i)
    (e : ∀ i, P i) : ∀ i, P i :=
  fun i => e i + c i (f i (e (prev i)))

theorem collision (prev : ι → ι) (c : ∀ i, K i → P i)
    [Nonempty ι] (h : ∀ i, Active (c i)) :
    ∃ f, ¬ Injective (test prev c f) := by
  classical
  unfold Active at h
  choose x y hne using h
  let d : ∀ i, P i := fun i => c i (x i) - c i (y i)
  have dn (i) : d i ≠ 0 := sub_ne_zero.mpr (hne i)
  let f : ∀ i, P (prev i) → K i := fun i e => if e = 0 then x i else y i
  refine ⟨f, fun hi => ?_⟩
  have eq : test prev c f d = test prev c f 0 := by
    funext i
    simp only [test, f, ite_eq_right (dn _), Pi.zero_apply, ite_true, zero_add]
    exact sub_add_cancel _ _
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact dn i (congrFun (hi eq) i)

theorem inactive_injective (prev : ι → ι) (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (c : ∀ i, K i → P i) {j : ι} (hj : ¬ Active (c j))
    (f : ∀ i, P (prev i) → K i) : Injective (test prev c f) := by
  intro u v huv
  have base : u j = v j := by
    have eq := congrFun huv j
    unfold test at eq
    have same (a b) : c j a = c j b := by
      by_contra hn
      exact hj ⟨a,b,hn⟩
    rw [same _ (f j (v (prev j)))] at eq
    exact add_right_cancel eq
  have step (i : ι) (hi : u (prev i) = v (prev i)) : u i = v i := by
    have eq := congrFun huv i
    unfold test at eq
    rw [hi] at eq
    exact add_right_cancel eq
  funext i
  obtain ⟨n,hn⟩ := cycle i j
  induction n generalizing i with
  | zero => change i = j at hn; subst i; exact base
  | succ n ih => exact step i (ih _ (by simpa only [iterate_succ_apply] using hn))

/-- The excluded case is exactly simultaneous activity. -/
theorem exclusion [Fintype ι] [Nonempty ι] [∀ i, Fintype (P i)]
    (prev : ι → ι) (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (c : ∀ i, K i → P i) :
    (∀ f, Bijective (test prev c f)) ↔ ¬ ∀ i, Active (c i) := by
  classical
  constructor
  · intro pass all
    obtain ⟨f,h⟩ := collision prev c all
    exact h (pass f).1
  · intro h f
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact (inactive_injective prev cycle c hj f).bijective_of_finite

variable {F Y : Type} [Field F]

def Along (c : F × F → Y) (v : F × F) : Prop :=
  ∃ x y t, c (x,y) ≠ c (x+t*v.1,y+t*v.2)

/-- The diagonal and its rotated image span the plane. -/
theorem axis (c : F × F → Y) (i : F) (hi : i ≠ 0) (two : (2 : F) ≠ 0)
    (h : Active c) : Along c (1,1) ∨ Along c (i,-i) := by
  obtain ⟨⟨x,y⟩,⟨u,v⟩,hne⟩ := h
  let s := ((u-x)+(v-y))/2
  let t := ((u-x)-(v-y))/(2*i)
  by_cases diag : c (x,y) = c (x+s*1,y+s*1)
  · right
    refine ⟨x+s*1,y+s*1,t,?_⟩
    have hx : x+s*1+t*i = u := by unfold s t; field_simp; ring
    have hy : y+s*1+t*(-i) = v := by unfold s t; field_simp; ring
    change c _ ≠ c (x+s*1+t*i,y+s*1+t*(-i))
    rw [hx,hy,← diag]
    exact hne
  · exact Or.inl ⟨x,y,s,diag⟩

/-- A realization depending only on the sum never activates the odd turn. -/
theorem odd_inactive (g : F → Y) (i : F) :
    ¬ Along (fun p => g (p.1+p.2)) (i,-i) := by
  rintro ⟨x,y,t,h⟩
  apply h
  dsimp
  congr 1
  ring

end QuarterTurns.Frame
