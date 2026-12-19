import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel

/-! Section 4.2. Exact inversion on a position square, including the low digit
carry. X indexes all private and clock choices left after the target inputs
have been fixed. The seed inversion and the active-block inversion supply
the two different local injectivity hypotheses. -/

namespace QuarterTurns.Position
open Function
variable {L : ℕ} [NeZero L]

abbrev Digit (L : ℕ) := ZMod L
abbrev Coord (L : ℕ) := ZMod (L * L)

def low (L : ℕ) : Coord L →+* Digit L :=
  ZMod.castHom (dvd_mul_right L L) _

def lift (x : Digit L) : Coord L := ↑x.val
def high (x : Digit L) : Coord L := ↑(L * x.val)

@[simp] theorem low_lift (x : Digit L) : low L (lift x) = x := by
  rw [lift, map_natCast, ZMod.natCast_zmod_val]

omit [NeZero L] in
@[simp] theorem low_high (x : Digit L) : low L (high x) = 0 := by
  rw [high, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem high_injective : Injective (high (L := L)) := by
  intro x y h
  have hv := Nat.ModEq.mul_left_cancel' (NeZero.ne L)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv

theorem high_add (x y : Digit L) : high (x+y) = high x + high y := by
  unfold high
  rw [← Nat.cast_add, ← Nat.mul_add, ZMod.natCast_eq_natCast_iff]
  refine Nat.ModEq.mul_left' (n := L) L ?_
  rw [ZMod.val_add]
  exact Nat.mod_mod _ _

@[simp] theorem high_neg (x : Digit L) : high (-x) = -high x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← high_add, neg_add_cancel]
  simp [high]

/-- A window may be reversed by a half turn. -/
def signed {A : Type} [Neg A] (rev : Bool) (x : A) := if rev then -x else x

theorem signed_injective {A : Type} [AddCommGroup A] (rev : Bool) :
    Injective (signed (A := A) rev) := by
  intro x y
  cases rev <;> simp [signed]

omit [NeZero L] in
@[simp] theorem low_signed (rev : Bool) (x : Coord L) :
    low L (signed rev x) = signed rev (low L x) := by
  cases rev <;> simp [signed]

/-- A record has first low digit zero. Its second low digit is the
displacement Z-v. The other high digit is completely free. -/
def record (v w Z : Digit L) : Coord L × Coord L :=
  (high v, high w + lift (Z-v))

/-- Indices are v, w, τ, window offset j, and private index x. -/
abbrev Sources (L : ℕ) (X : Type) := Digit L × Digit L × Digit L × Digit L × X
abbrev Targets (L : ℕ) (X : Type) := Coord L × Coord L × X

variable {X : Type} [Fintype X]

theorem same_size : Fintype.card (Sources L X) = Fintype.card (Targets L X) := by
  simp only [Sources, Targets, Digit, Coord, Fintype.card_prod, ZMod.card, Nat.mul_assoc]

/-- The actual offsets after zero or two turns. -/
def parallelMap (rev : Bool) (Z : Digit L → X → Digit L) (out : Digit L → X → X)
    (s : Sources L X) : Targets L X :=
  let (v,w,t,j,x) := s
  let r := record v w (Z v x)
  (r.1 + signed rev (high t + lift j), r.2 + signed rev (lift (-t)), out v x)

/-- A joint inverse for (Z, c, β) suffices for both even rotations. -/
theorem parallel_bijective (rev : Bool) (Z : Digit L → X → Digit L)
    (out : Digit L → X → X)
    (seed : Injective (fun vx : Digit L × X => (Z vx.1 vx.2, out vx.1 vx.2))) :
    Bijective (parallelMap rev Z out) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, same_size⟩
  rintro ⟨v,w,t,j,x⟩ ⟨v',w',t',j',x'⟩ h
  simp only [parallelMap, record, Prod.mk.injEq] at h
  obtain ⟨hu,hw,ho⟩ := h
  have hj := congrArg (low L) hu
  simp only [map_add, low_high, low_signed, low_lift, zero_add] at hj
  obtain rfl := signed_injective rev hj
  have hv : v + signed rev t = v' + signed rev t' := by
    apply high_injective
    cases rev
    · simp [signed, ← add_assoc] at hu
      simpa [signed, high_add] using hu
    · have hn (a b : Coord L) : -(a+b) = -a + -b := by abel
      simp only [signed, ite_true, hn, ← add_assoc, add_left_inj] at hu
      simpa [signed, high_add] using hu
  have hz := congrArg (low L) hw
  simp only [map_add, low_high, low_lift, zero_add, low_signed] at hz
  have he : Z v x = Z v' x' := by
    have e : Z v x - (v + signed rev t) = Z v' x' - (v' + signed rev t') := by
      have ha (y v t : Digit L) : y - (v + signed rev t) = y - v + signed rev (-t) := by
        cases rev <;> simp [signed] <;> abel
      rw [ha,ha]; exact hz
    rw [hv] at e
    exact sub_left_inj.mp e
  have hs : (v,x) = (v',x') := seed (Prod.ext he ho)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
  obtain rfl := signed_injective rev (add_left_cancel hv)
  obtain rfl := high_injective (add_right_cancel (add_right_cancel hw))
  rfl

/-- After one or three turns the first offset uses only τ. -/
def perpendicularMap (rev : Bool) (Z : Digit L → X → Digit L)
    (out : Digit L → X → X) (s : Sources L X) : Targets L X :=
  let (v,w,t,j,x) := s
  let r := record v w (Z v x)
  (r.1 - signed rev (lift (-t)), r.2 + signed rev (high t + lift j), out v x)

/-- For odd rotations a pointwise inverse for the companion digit suffices.
No hypothesis about Z is needed here. -/
theorem perpendicular_bijective (rev : Bool) (Z : Digit L → X → Digit L)
    (out : Digit L → X → X) (companion : ∀ v, Injective (out v)) :
    Bijective (perpendicularMap rev Z out) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, same_size⟩
  rintro ⟨v,w,t,j,x⟩ ⟨v',w',t',j',x'⟩ h
  simp only [perpendicularMap, record, Prod.mk.injEq] at h
  obtain ⟨hu,hw,ho⟩ := h
  have ht := congrArg (low L) hu
  simp [signed] at ht
  obtain rfl : t = t' := by cases rev <;> simpa using ht
  obtain rfl := high_injective (sub_left_inj.mp hu)
  obtain rfl := companion v ho
  have hj := congrArg (low L) hw
  simp only [map_add, low_high, low_signed, low_lift, zero_add, add_right_inj] at hj
  obtain rfl := signed_injective rev hj
  obtain rfl := high_injective (add_right_cancel (add_right_cancel hw))
  rfl

end QuarterTurns.Position
