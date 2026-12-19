import QuarterTurns.Symbol
import Mathlib.Tactic.FinCases

/-! Address paths. Original vertices and directed links have separate
coordinates. Parallel links, including opposite links, are allowed. -/
namespace QuarterTurns.Address
open Function
open scoped Classical
variable {V E : Type}

inductive Node (V E : Type)
  | vertex (v : V)
  | enter (e : E)
  | middle (e : E)
  | leave (e : E)
open Node

abbrev Axis (V E : Type) := V ⊕ E
abbrev Edge (E : Type) := E × Fin 4

structure Links (V E : Type) where
  src : E → V
  dst : E → V
  distinct : ∀ e, src e ≠ dst e

namespace Links
variable (L : Links V E)

def support : Node V E → Set (Axis V E)
  | vertex v => {.inl v}
  | enter e => {.inl (L.src e),.inr e}
  | middle e => {.inl (L.src e),.inl (L.dst e),.inr e}
  | leave e => {.inl (L.dst e),.inr e}

theorem unique : Injective L.support := by
  intro x y he
  have v (a : V) : Sum.inl a ∈ L.support x ↔ Sum.inl a ∈ L.support y := by rw [he]
  have r (e : E) : Sum.inr e ∈ L.support x ↔ Sum.inr e ∈ L.support y := by rw [he]
  cases x <;> cases y <;> simp [support] at v r ⊢ <;> try grind [distinct]
  all_goals
    rename_i e f
    have := v (L.src e)
    have := v (L.dst e)
    grind [distinct]

def axis (p : Edge E) : Axis V E :=
  ![Sum.inr p.1,Sum.inl (L.dst p.1),Sum.inl (L.src p.1),Sum.inr p.1] p.2

def start (p : Edge E) : Node V E :=
  ![vertex (L.src p.1),enter p.1,middle p.1,leave p.1] p.2

def finish (p : Edge E) : Node V E :=
  ![enter p.1,middle p.1,leave p.1,vertex (L.dst p.1)] p.2

theorem ends (p : Edge E) : L.start p ≠ L.finish p := by
  rcases p with ⟨e,i⟩
  fin_cases i <;> simp [start,finish]

theorem varies (p : Edge E) (i : Axis V E) :
    (i ∈ L.support (L.start p) ↔ i ∈ L.support (L.finish p)) ↔ i ≠ L.axis p := by
  rcases p with ⟨e,j⟩
  have := L.distinct e
  fin_cases j <;> cases i <;> simp [axis,start,finish,support] <;> grind

/-- On the binary subcube a line has just two possible addresses. -/
theorem on_edge (p : Edge E) (x : Node V E)
    (same : ∀ i, i ≠ L.axis p → (i ∈ L.support x ↔ i ∈ L.support (L.start p))) :
    x = L.start p ∨ x = L.finish p := by
  by_cases h : L.axis p ∈ L.support x ↔ L.axis p ∈ L.support (L.start p)
  · left
    apply L.unique
    ext i
    by_cases hi : i = L.axis p
    · exact hi.symm ▸ h
    · exact same i hi
  · right
    apply L.unique
    ext i
    by_cases hi : i = L.axis p
    · subst i
      have := L.varies p (L.axis p)
      tauto
    · exact (same i hi).trans ((L.varies p i).mpr hi)

theorem endpoints_unique (p q : Edge E)
    (h : (L.start p = L.start q ∧ L.finish p = L.finish q) ∨
      (L.start p = L.finish q ∧ L.finish p = L.start q)) : p = q := by
  rcases p with ⟨e,i⟩
  rcases q with ⟨f,j⟩
  fin_cases i <;> fin_cases j <;> simp [start,finish] at h ⊢ <;> grind [distinct]

theorem lines_unique (p q : Edge E) (ax : L.axis p = L.axis q)
    (line : ∀ i, i ≠ L.axis p → (i ∈ L.support (L.start q) ↔ i ∈ L.support (L.start p))) :
    p = q := by
  have a := L.on_edge p _ line
  have b := L.on_edge p (L.finish q) fun i hi =>
    ((L.varies q i).mpr (ax ▸ hi)).symm.trans (line i hi)
  have := L.ends q
  exact L.endpoints_unique p q (by grind)

variable {D : Axis V E → Type} [∀ i, Zero (D i)] [∀ i, One (D i)] [∀ i, NeZero (1 : D i)]

noncomputable def code (D : Axis V E → Type) [∀ i, Zero (D i)] [∀ i, One (D i)]
    (x : Node V E) (i : Axis V E) : D i := if i ∈ L.support x then 1 else 0

theorem code_eq (x y : Node V E) (i : Axis V E) :
    L.code D x i = L.code D y i ↔ (i ∈ L.support x ↔ i ∈ L.support y) := by
  simp only [code]
  split_ifs <;> simp_all [NeZero.ne (1 : D i),Ne.symm (NeZero.ne (1 : D i))]

theorem embedded : Injective (L.code D) := by
  intro x y h
  exact L.unique (Set.ext fun i => (L.code_eq x y i).mp (congrFun h i))

theorem assigned (p q : Edge E) (ax : L.axis p = L.axis q)
    (line : ∀ i, i ≠ L.axis p → L.code D (L.start q) i = L.code D (L.start p) i) : p = q :=
  L.lines_unique p q ax (fun i hi => (L.code_eq _ _ i).mp (line i hi))

/-- Permitted activity on each assigned line, in actual axis coordinates. -/
def Allowed (D : Axis V E → Type) [∀ i, Zero (D i)] [∀ i, One (D i)]
    (bit : E → Node V E → Prop) (p : Edge E) (i : D (L.axis p)) :=
  (i = L.code D (L.start p) (L.axis p) ∧ ¬ bit p.1 (L.start p)) ∨
  (i = L.code D (L.finish p) (L.axis p) ∧ bit p.1 (L.finish p))

omit [∀ i, NeZero (1 : D i)] in
theorem transmit (bit : E → Node V E → Prop) (live : ∀ p : Edge E, D (L.axis p) → Prop)
    (force : ∀ p, ∃ i, live p i)
    (allow : ∀ p i, live p i → L.Allowed D bit p i) (e : E) :
    bit e (vertex (L.src e)) → bit e (vertex (L.dst e)) := by
  have step (p : Edge E) : bit p.1 (L.start p) → bit p.1 (L.finish p) :=
    Symbol.implication _ _ _ _ (live p) (force p) (allow p)
  exact fun h => step (e,3) (step (e,2) (step (e,1) (step (e,0) h)))

omit [∀ i, NeZero (1 : D i)] in
theorem share (bit : E → Node V E → Prop) (live : ∀ p : Edge E, D (L.axis p) → Prop)
    (force : ∀ p, ∃ i, live p i) (allow : ∀ p i, live p i → L.Allowed D bit p i)
    {I : Type} (next : I → I) (orbit : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (link : I → E) (value : I → Prop)
    (source : ∀ i, bit (link i) (vertex (L.src (link i))) ↔ value i)
    (target : ∀ i, bit (link i) (vertex (L.dst (link i))) ↔ value (next i)) (i j : I) :
    value i ↔ value j :=
  Symbol.cycle next orbit value (fun k h => (target k).mp
    (L.transmit bit live force allow (link k) ((source k).mpr h))) i j

omit [∀ i, NeZero (1 : D i)] in
theorem forward (bit : E → Prop) (p : Edge E) :
    ∃! i, L.Allowed D (fun e _ => bit e) p i := by
  by_cases h : bit p.1 <;> simp [Allowed,h]

end Links
end QuarterTurns.Address
