import QuarterTurns.CoordinateLocks

/-! The two coordinate vertices, the rectangle conjunctions, and the
guarded restrictions that make X, P, Y and Q one-variable functions. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Position Guard Grid Channel Lift Bundle Copies Book
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

abbrev Key := Bool × Bool
def modulus : Key → ℕ
  | (_,false) => N
  | (false,true) => P N
  | (true,true) => Q N
abbrev Keys := Key ⊕ Bool
abbrev Flags := Bool → Bool
abbrev SymbolAt (j : Key) := ZMod (modulus N j)
def Values : Keys → Type
  | .inl j => SymbolAt N j
  | .inr _ => Flags
abbrev Data := Record N l (Values N)
abbrev Labels := Book.extend N l (Values N)
abbrev Request := Conditions N l (Labels N l)
def field (j : Key) : Var N l (Option Keys) := .inr (.inr (.inr (some (.inl j))))
def value (u : Data N l) (j : Key) : SymbolAt N j := u (field N l j)

def bit (u : Data N l) (j : Book.Wire N l) := (message N l (Values N) u).2 (j,false) = true
def atNode (u : Data N l) (j : Book.Vertex N l) :=
  (message N l (Values N) u).1 = code N l (.vertex j)

def answer {p : ℕ} [Fact p.Prime] (x : ZMod N) (v : ZMod p) : Ask N p → Prop
  | .inl h => v = h
  | .inr (.inl h) => QuarterTurns.Order.Member h v
  | .inr (.inr h) => (v = 0 ∧ x = h) ∨ (v = 1 ∧ x = h+1) ∨ (v = 2 ∧ x = h+2)

def permission (s : Bool) : Var N l (Option Keys) := .inr (.inr (.inr (some (.inr s))))
def flags (u : Data N l) (s : Bool) : Flags := u (permission N l s)
def exclusive (f : Flags) := ¬ (f false = true ∧ f true = true)

/-- At the test end of a selected wire, at most one perpendicular
seed can have permission to vary. -/
def runLegal (u : Data N l) :=
  (∀ t, atNode N l u (.horizontal (.inr t)) → bit N l u (.horizontal (.inr t)) →
    exclusive (flags N l u true)) ∧
  (∀ t, atNode N l u (.vertical (.inr t)) → bit N l u (.vertical (.inr t)) →
    exclusive (flags N l u false))

def vertices (u : Data N l) :=
  (atNode N l u .x →
    (∀ t, bit N l u (.horizontal t) ↔ answer N (p := P N) (value N l u (false,false))
      (value N l u (false,true)) t) ∧
    ∀ t, bit N l u (.col t) ↔ column t.val (value N l u (false,false) : ZMod N)) ∧
  (atNode N l u .y →
    (∀ t, bit N l u (.vertical t) ↔ answer N (p := Q N) (value N l u (true,false))
      (value N l u (true,true)) t) ∧
    ∀ t, bit N l u (.row t) ↔ row t.val (value N l u (true,false) : ZMod N)) ∧
  ∀ t, atNode N l u (.bar t) →
    (bit N l u (.product t) ↔ bit N l u (.col t) ∧ bit N l u (.row t))

def legal (u : Data N l) := vertices N l u ∧ runLegal N l u

def size : Key → ℕ
  | (_,false) => N
  | (false,true) => P N * P N
  | (true,true) => Q N * Q N

def coord : ∀ j, Base N →+ ZMod (size N j)
  | (false,false) => (AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)
  | (true,false) => (AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _)
  | (false,true) => (AddMonoidHom.fst _ _).comp
      ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
  | (true,true) => (AddMonoidHom.fst _ _).comp
      ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))

variable [NeZero N]
instance finiteValues : ∀ j, Fintype (Values N j)
  | .inr _ => inferInstanceAs (Fintype Flags)
  | .inl (_,false) => inferInstanceAs (Fintype (ZMod N))
  | .inl (false,true) => inferInstanceAs (Fintype (ZMod (P N)))
  | .inl (true,true) => inferInstanceAs (Fintype (ZMod (Q N)))

def needs (j : Key) : Request N l :=
  fun a _ => Locked N l (coord N j) (fun w => F N l (Labels N l) (a w))
    (fun w => value N l (a w) j)

def locks : Request N l := fun a d => ∀ j, needs N l j a d

theorem implement : Implemented N l (Labels N l) (locks N l) := by
  intro f
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  have ex (j : Key) : Nonempty (Constraint f (win N l) (spin N l) (reply N l) (needs N l j)) := by
    let a := Guard.supportConstraint f (reply N l) inj rot _ (keep_closed N l) (field N l j)
    let b := Guard.pairConstraint f (reply N l) inj rot (primary N l) (preserve N l (coord N j))
      (.inl none) (field N l j) (by simp [field])
    exact ⟨a.both b⟩
  exact ⟨Constraint.all (req := needs N l) (fun j => Classical.choice (ex j))⟩

end
end QuarterTurns.Circuit.Layout.VertexTests
