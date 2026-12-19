import QuarterTurns.Frame
import QuarterTurns.Order
import QuarterTurns.Clock

/-! Ordinary variables, separating all symbols in a single colouring,
and the address equations. -/
namespace QuarterTurns.Symbol
open Function
variable {J Y : Type} {K : J → Type}

/-- An active label has a witness changing only its own digit. -/
def Uses (f : ((j : J) → K j) → Y) (j : J) :=
  ∃ x y, (∀ l, l ≠ j → x l = y l) ∧ f x ≠ f y

theorem active [Fintype J] {f : ((j : J) → K j) → Y} (h : Frame.Active f) :
    ∃ j, Uses f j := by
  classical
  by_contra hn
  have fixed (s : Finset J) (x y : (j : J) → K j)
      (same : ∀ l ∉ s, x l = y l) : f x = f y := by
    induction s using Finset.induction_on generalizing x with
    | empty => rw [show x = y from funext (fun l => same l (by simp))]
    | @insert j s hj ih =>
      let z := update x j (y j)
      have equal : f x = f z := by
        by_contra ne
        exact hn ⟨j,x,z,fun l hl => (update_of_ne hl _ _).symm,ne⟩
      rw [equal]
      apply ih
      intro l hl
      by_cases he : l = j
      · subst l; simp [z]
      · rw [show z l = x l from update_of_ne he _ _]
        exact same l (by simp [he,hl])
  obtain ⟨x,y,hxy⟩ := h
  exact hxy (fixed Finset.univ x y (fun l hl => False.elim (hl (Finset.mem_univ _))))

/-- Two or more independent copies, with unequal labels excluded across
distinct copies, give a single well-defined symbol. -/
theorem singleton {I : Type} [Nontrivial I] (uses : I → J → Prop)
    (live : ∀ i, ∃ l, uses i l)
    (consistent : ∀ i j, i ≠ j → ∀ l m, uses i l → uses j m → l = m) :
    ∃ l, ∀ i m, uses i m ↔ m = l := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  obtain ⟨l,hl⟩ := live i
  obtain ⟨m,hm⟩ := live j
  have e := consistent i j hij l m hl hm
  subst m
  have unique (k : I) (u : J) (hu : uses k u) : u = l := by
    by_cases h : k = i
    · subst k; exact consistent i j hij u l hu hm
    · exact consistent k i h u l hu hl
  refine ⟨l,fun k n => ⟨unique k n,?_⟩⟩
  rintro rfl
  obtain ⟨u,hu⟩ := live k
  rwa [← unique k u hu]

variable {W : Type}

/-- Copy (u,v) is dedicated to separating the pair of positions u,v.
Different private types for different copies are allowed. -/
theorem separate {Out : W × W → Type} (S : W → J) (D : W × W → J → Type)
    [∀ i j, Nonempty (D i j)]
    (c : ∀ i : W × W, W → ((j : J) → D i j) → Out i)
    (spec : ∀ i w l, Uses (c i w) l ↔ l = S w) :
    ∃ k : ∀ i j, D i j, ∀ u v, (∀ i, c i u (k i) = c i v (k i)) → S u = S v := by
  classical
  have pick (i : W × W) :
      ∃ k : ∀ j, D i j, c i i.1 k = c i i.2 k → S i.1 = S i.2 := by
    by_cases e : S i.1 = S i.2
    · exact ⟨fun _ => Classical.arbitrary _,fun _ => e⟩
    by_contra! h
    have eq : c i i.1 = c i i.2 := funext (fun k => (h k).1)
    have hu := (spec i i.1 (S i.1)).mpr rfl
    rw [eq] at hu
    exact e ((spec i i.2 _).mp hu)
  choose k hk using pick
  exact ⟨k,fun u v h => hk (u,v) (h (u,v))⟩

/-- A nonempty active set restricted to two permitted endpoints enforces
the corresponding Boolean implication. -/
theorem implication {I : Type} (src dst : I) (b b' : Prop)
    (live : I → Prop) (h : ∃ i, live i)
    (allow : ∀ i, live i → (i = src ∧ ¬b) ∨ (i = dst ∧ b')) :
    b → b' := by
  obtain ⟨i,hi⟩ := h
  exact fun hb => (Or.resolve_left (allow _ hi) (fun u => u.2 hb)).2

theorem cycle {I : Type} (next : I → I) (orbit : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (bit : I → Prop) (link : ∀ i, bit i → bit (next i)) (i j : I) : bit i ↔ bit j := by
  have aux (a b : I) (ha : bit a) : bit b := by
    obtain ⟨n,rfl⟩ := orbit a b
    induction n with
    | zero => exact ha
    | succ n ih => rw [iterate_succ_apply']; exact link _ ih
  exact ⟨aux i j,aux j i⟩

/-- Equation (17) of Yang and Shen determines an affine bijection in
each address coordinate. -/
theorem address {p : ℕ} [Fact p.Prime] (T U S : ZMod p → ZMod p)
    (eq : ∀ t u, T t + U u = S (t+u)) (varies : Frame.Active U) :
    ∃ a : ZMod p, a ≠ 0 ∧ Bijective T ∧ Bijective U ∧
      (∀ t, T t = a*t + T 0) ∧ (∀ u, U u = a*u + U 0) := by
  let f (z) := S z - S 0
  have t (x) : T x = f x + T 0 := by
    have h := eq x 0
    have h' := eq 0 0
    rw [add_zero] at h h'
    unfold f; rw [← h, ← h']; abel
  have u (x) : U x = f x + U 0 := by
    have h := eq 0 x
    have h' := eq 0 0
    rw [zero_add] at h h'
    unfold f; rw [← h, ← h']; abel
  have add (x y) : f (x+y) = f x + f y := by
    change S (x+y) - S 0 = _
    have h' := eq 0 0
    rw [zero_add] at h'
    rw [← eq,← h',t x,u y]; abel
  have lin (x : ZMod p) : f x = f 1 * x := by
    rw [← ZMod.natCast_zmod_val x]
    generalize x.val = k
    induction k with
    | zero => simp [f]
    | succ k ih => rw [Nat.cast_succ,add,ih,mul_add,mul_one]
  have fa (x) : T x = f 1 * x + T 0 := (t x).trans (by rw [lin x])
  have fb (x) : U x = f 1 * x + U 0 := (u x).trans (by rw [lin x])
  have nz : f 1 ≠ 0 := by
    intro he
    obtain ⟨x,y,h⟩ := varies
    exact h (by rw [fb x,fb y,he,zero_mul,zero_mul])
  refine ⟨f 1,nz,Injective.bijective_of_finite ?_,Injective.bijective_of_finite ?_,fa,fb⟩
  · intro x y he; rw [fa x,fa y] at he; exact mul_left_cancel₀ nz (add_right_cancel he)
  · intro x y he; rw [fb x,fb y] at he; exact mul_left_cancel₀ nz (add_right_cancel he)

end QuarterTurns.Symbol
