import QuarterTurns.CircuitControl

/-! Ordinary variables for the frame and the address system. The first
summand holds F and every U. The next two hold T and S, leaving a
separate summand for arbitrary additional variables. -/
namespace QuarterTurns.Circuit.Layout.Book
open Function Parameters Layers Channel Lift Bundle Copies
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) {E : Type} (L : E → Type)

abbrev Axis := Axes N (P N) (Q N) l
abbrev Var (E : Type) := Names N l ⊕ Axis N l ⊕ Axis N l ⊕ E

def lab : Var N l E → Type
  | .inl i => Letter N l i
  | .inr (.inl i) => Letter N l (some i)
  | .inr (.inr (.inl i)) => Letter N l (some i)
  | .inr (.inr (.inr j)) => L j

instance finiteLab [∀ j, Fintype (L j)] : ∀ i, Fintype (lab N l L i)
  | .inl i => inferInstanceAs (Fintype (Letter N l i))
  | .inr (.inl i) => inferInstanceAs (Fintype (Letter N l (some i)))
  | .inr (.inr (.inl i)) => inferInstanceAs (Fintype (Letter N l (some i)))
  | .inr (.inr (.inr j)) => inferInstanceAs (Fintype (L j))

abbrev Labels := ∀ j, lab N l L j
abbrev Conditions := Request (lab N l L) (W N l) (D N l)
abbrev Family := Σ i : Names N l, Test N l i
abbrev Limits := Σ i : Names N l, Ban N l i

def F (u : Labels N l L) : Letter N l none := u (.inl none)
def U (u : Labels N l L) (i : Axis N l) : Letter N l (some i) := u (.inl (some i))
def T (u : Labels N l L) (i : Axis N l) : Letter N l (some i) := u (.inr (.inl i))
def S (u : Labels N l L) (i : Axis N l) : Letter N l (some i) := u (.inr (.inr (.inl i)))

def sums (u : Labels N l L) := ∀ i, T N l L u i + U N l L u i = S N l L u i

variable [NeZero N]
def checks (g : Family N l) := test N l g.1 g.2
def rules (g : Limits N l) := restriction N l g.1 g.2
def index (g : Limits N l) : Var N l E := .inl g.1
def value (g : Limits N l) : lab N l L (index N l g) := g.2.2.val

def required {C : Type} (v : C → Var N l E)
    (target : ∀ g, lab N l L (v g)) :
    ∀ g : Limits N l ⊕ C, lab N l L (Sum.elim (index N l) v g)
  | .inl g => value N l L g
  | .inr g => target g

variable {H C : Type} (ok : Labels N l L → Prop)
    (extra : H → Finset (W N l × D N l))
    (rule : C → Rule (spin N l) (reply N l)) (v : C → Var N l E)
    (target : ∀ g, lab N l L (v g))

theorem forced :
    Forced (win N l) ok (Sum.elim (checks N l) extra) (Sum.elim (rules N l) rule)
      (Sum.elim (index N l) v) (required N l L v target) (inc N l none) (.inl none) := by
  intro E base a tests _ restrictions
  exact Layout.change N l none base (fun u => tests (.inl ⟨none,u⟩))
    (fun z => F N l L (a (origin base z))) (fun u => restrictions (.inl ⟨none,u⟩))

abbrev Task := Unit ⊕ Axis N l ⊕ Axis N l ⊕ Axis N l

def task : Task N l → Conditions N l L
  | .inl _ => fun a _ => Guard.Factors (read N l none) (fun w => F N l L (a w))
  | .inr (.inl i) => fun a _ => Guard.Factors (y N l (some i)) (fun w => U N l L (a w) i)
  | .inr (.inr (.inl i)) => fun a _ => Guard.Factors (x N l (some i)) (fun w => T N l L (a w) i)
  | .inr (.inr (.inr i)) => Guard.pairRequest (primary N l) (dir N l (some i))
      (.inl none) (.inr (.inr (.inl i))) (lab N l L) (D N l)

variable [Fintype E] [∀ j, Fintype (L j)]
instance finiteVar : Fintype (Var N l E) :=
  @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ inferInstance (instFintypeSum _ _))

def build (f : ∀ j, Ordinary.Data (Alphabet (lab N l L) (W N l) j)) (g : Task N l) :
    Constraint f (win N l) (spin N l) (reply N l) (task N l L g) := by
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  rcases g with _|i|i|i
  · exact Guard.supportConstraint f _ inj rot _ (read_closed N l none) (.inl none)
  · exact Guard.supportConstraint f _ inj rot _ (y_closed N l (some i)) (.inl (some i))
  · exact Guard.supportConstraint f _ inj rot _ (x_closed N l (some i)) (.inr (.inl i))
  · exact Guard.pairConstraint f _ inj rot _ _ (.inl none) (.inr (.inr (.inl i))) (by simp)

end
end QuarterTurns.Circuit.Layout.Book
