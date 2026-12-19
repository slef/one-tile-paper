import QuarterTurns.Geometry
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Section 1. Subtracting the modified lift equations, expressed using
unique witnesses rather than integer convolutions. Each index of a test
stands for one element of its finite set. The lift and the modified lifts
are lists of lattice representatives. -/

namespace QuarterTurns.Lift
open Function

variable {G : Type} [AddCommGroup G] {T I : Type}

def Exact (E : Set G) (r : T → G) : Prop :=
  ∀ x : G, ∃! t, x - r t ∈ E

def Periods (E : Set Cell) : AddSubgroup Cell where
  carrier := {b | ∀ x, x ∈ E ↔ x - b ∈ E}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro b c hb hc x
    rw [← sub_sub]
    exact (hb x).trans (hc (x-b))
  neg_mem' := by
    intro b hb x
    simpa using (hb (x+b)).symm

/-- If two exact factorizations differ at only one representative, their
difference belongs to the stabilizer, with no density assumptions. -/
theorem changed {E : Set Cell} {r r' : T → Cell} (j : T) (b : Cell)
    (diff : r' j = r j + b) (same : ∀ t, t ≠ j → r' t = r t)
    (h : Exact E r) (h' : Exact E r') : b ∈ Periods E := by
  intro x
  let z := x + r j
  have e : z - r j = x := add_sub_cancel_right _ _
  have e' : z - r' j = x - b := by rw [diff, ← sub_sub,e]
  rw [← e' , ← e]
  constructor
  · intro hm
    obtain ⟨t,ht,_⟩ := h' z
    by_cases hj : t = j
    · exact hj ▸ ht
    · rw [same _ hj] at ht
      exact False.elim (hj ((h z).unique ht hm))
  · intro hm
    obtain ⟨t,ht,_⟩ := h z
    by_cases hj : t = j
    · exact hj ▸ ht
    · rw [← same _ hj] at ht
      exact False.elim (hj ((h' z).unique ht hm))

variable (π : Cell →+ G)

theorem descend (E : Set Cell) (h : π.ker ≤ Periods E) :
    E = π ⁻¹' (π '' E) := by
  ext x
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,he⟩
    have hp : y-x ∈ Periods E := h (by
      change π (y-x) = 0
      rw [map_sub,he,sub_self])
    simpa using (hp y).mp hy

theorem lift_iff (onto : Surjective π) (S : Set G) (r : T → Cell) :
    Exact (π ⁻¹' S) r ↔ Exact S (π ∘ r) := by
  constructor
  · intro h z
    obtain ⟨x,rfl⟩ := onto z
    simpa only [Set.mem_preimage, map_sub, comp_apply] using h x
  · intro h x
    simpa only [Set.mem_preimage, map_sub, comp_apply] using h (π x)

/-- A family with a possibly different finite index type for each test. -/
structure Family (π : Cell →+ G) (I : Type) where
  idx : I → Type
  finite : ∀ i, Fintype (idx i)
  original : ∀ i, idx i → Cell
  special : I
  entry : idx special
  basis : Set Cell
  spans : AddSubgroup.closure basis = π.ker

variable {π}
namespace Family
variable (F : Family π I)

noncomputable def moved (b : Cell) (t : F.idx F.special) : Cell := by
  classical
  exact F.original F.special t + if t = F.entry then b else 0

def Simultaneous (E : Set Cell) : Prop :=
  (∀ i, Exact E (F.original i)) ∧ ∀ b ∈ F.basis, Exact E (F.moved b)

theorem factor (onto : Surjective π) (E : Set Cell) :
    F.Simultaneous E ↔
      ∃ S : Set G, E = π ⁻¹' S ∧ ∀ i, Exact S (π ∘ F.original i) := by
  classical
  constructor
  · rintro ⟨original,modified⟩
    have periods : π.ker ≤ Periods E := by
      rw [← F.spans, AddSubgroup.closure_le]
      intro b hb
      exact changed F.entry b (by simp [moved]) (by intro t ht; simp [moved,ht])
        (original F.special) (modified b hb)
    have he := descend π E periods
    refine ⟨π '' E,he, fun i => (lift_iff π onto _ _).mp ?_⟩
    rw [← he]; exact original i
  · rintro ⟨S,rfl,h⟩
    refine ⟨fun i => (lift_iff π onto _ _).mpr (h i), fun b hb => ?_⟩
    have hb' : π b = 0 := by
      change b ∈ π.ker
      rw [← F.spans]
      exact AddSubgroup.subset_closure hb
    apply (lift_iff π onto _ _).mpr
    have eq : π ∘ F.moved b = π ∘ F.original F.special := by
      funext t
      by_cases ht : t = F.entry <;> simp [moved,ht,hb']
    rw [eq]
    exact h F.special

end Family

/-- The selected horizontal and vertical centres, with their three offsets.
Their union E has no repetitions exactly when these entries inject into
the plane. -/
def barPoint (d : ℤ) (p : Bool × Cell) (k : Fin 3) : Cell :=
  p.2 + if p.1 then (0,(k.val - 1 : ℤ)*d) else ((k.val - 1 : ℤ)*d,0)

abbrev Entries (A : Set (Bool × Cell)) := A × Fin 3

def points (d : ℤ) (A : Set (Bool × Cell)) (u : Entries A) := barPoint d u.1.val u.2

def Partition (d : ℤ) (E : Set Cell) : Prop :=
  ∃ A : Set (Bool × Cell), Injective (points d A) ∧ Set.range (points d A) = E

/-- This counts representations even if the lift has accidental coincidences. -/
def Equation (d : ℤ) (A : Set (Bool × Cell)) (r : T → Cell) : Prop :=
  Bijective (fun p : T × Entries A => r p.1 + points d A p.2)

theorem no_repetition {d : ℤ} {A : Set (Bool × Cell)} {r : T → Cell}
    (j : T) (h : Equation d A r) : Injective (points d A) := by
  intro u v e
  exact (Prod.mk.inj (h.1 (a₁ := (j,u)) (a₂ := (j,v)) (congrArg (r j + ·) e))).2

theorem equation_iff {d : ℤ} {A : Set (Bool × Cell)}
    (hi : Injective (points d A)) (r : T → Cell) :
    Equation d A r ↔ Exact (Set.range (points d A)) r := by
  constructor
  · intro h x
    obtain ⟨⟨t,u⟩,he⟩ := h.2 x
    change r t + points d A u = x at he
    refine ⟨t, ⟨u, by rw [← he,add_sub_cancel_left]⟩, ?_⟩
    rintro s ⟨v,hv⟩
    have eq : r s + points d A v = r t + points d A u := by rw [he,hv,add_sub_cancel]
    exact (Prod.mk.inj (h.1 (a₁ := (s,v)) (a₂ := (t,u)) eq)).1
  · intro h
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ e
      change r i + points d A u = r j + points d A v at e
      have he := (h (r i + points d A u)).unique (y₁ := i) (y₂ := j)
        ⟨u, by rw [add_sub_cancel_left]⟩ ⟨v, by rw [e,add_sub_cancel_left]⟩
      subst j
      rw [hi (add_left_cancel e)]
    · intro z
      obtain ⟨j,⟨v,hv⟩,_⟩ := h z
      exact ⟨(j,v), by change r j + points d A v = z; rw [hv,add_sub_cancel]⟩

namespace Family
variable (F : Family π I)

def Equations (d : ℤ) : Prop :=
  ∃ A, (∀ i, Equation d A (F.original i)) ∧ ∀ b ∈ F.basis, Equation d A (F.moved b)

def FiniteTests (d : ℤ) : Prop :=
  ∃ S : Set G, (∀ i, Exact S (π ∘ F.original i)) ∧ Partition d (π ⁻¹' S)

/-- The finite-test formulation (1) is equivalent to simultaneous
lattice equations for the two sets of anchors. -/
theorem equations_iff (onto : Surjective π) (d : ℤ) :
    F.Equations d ↔ F.FiniteTests d := by
  constructor
  · rintro ⟨A,h,h'⟩
    have hi := no_repetition F.entry (h F.special)
    have sim : F.Simultaneous (Set.range (points d A)) :=
      ⟨fun i => (equation_iff hi _).mp (h i),
       fun b hb => (equation_iff hi _).mp (h' b hb)⟩
    obtain ⟨S,he,hS⟩ := (F.factor onto _).mp sim
    exact ⟨S,hS,A,hi,he⟩
  · rintro ⟨S,hS,A,hi,he⟩
    obtain ⟨h,h'⟩ := (F.factor onto _).mpr ⟨S,he,hS⟩
    exact ⟨A, fun i => (equation_iff hi _).mpr (h i),
      fun b hb => (equation_iff hi _).mpr (h' b hb)⟩

end Family

end QuarterTurns.Lift
