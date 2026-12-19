import QuarterTurns.ForwardMessage

/-! Canonical vertex records. Only the two coordinate vertices store
coordinate values. At run vertices the permissions are the live slots
of the chosen position recipe. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests PositionSeed
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

inductive Mode (p : ℕ)
  | plain
  | select (h : Digit p)
  | separate

def chooseMode : (s : Bool) → Book.Vertex N l → XY N → Mode (Pos.period N s)
  | false, .horizontal (.inl h), _ => .select h
  | true, .vertical (.inl h), _ => .select h
  | false, .vertical (.inr t), z =>
      if signal N l z (.vertical (.inr t)) then .separate else .plain
  | true, .horizontal (.inr t), z =>
      if signal N l z (.horizontal (.inr t)) then .separate else .plain
  | _, _, _ => .plain

def side : (s : Bool) → XY N → Digit (Pos.period N s)
  | false,z => z.2.1
  | true,z => z.2.2

abbrev Pattern (s : Bool) := Recipe (Pos.period N s)
  (ZMod (Pos.small N l s false)) (ZMod (Pos.small N l s true))

def recipe (s : Bool) : Mode (Pos.period N s) → Pattern N l s
  | .plain => Recipe.plain _ _ _
  | .select h => (Pos.pair N l s).choices.select h
  | .separate => (Pos.pair N l s).choices.separate

def planAt (s : Bool) (v : Book.Vertex N l) (z : XY N) :=
  recipe N l s (chooseMode N l s v z)

def available (s : Bool) (E : Pattern N l s) (i : Digit (Pos.period N s)) : Flags
  | false => decide (E.firstLive i)
  | true => decide (E.secondLive i)

theorem split_flags (s : Bool) (i : Digit (Pos.period N s)) :
    exclusive (available N l s (recipe N l s .separate) i) := by
  rintro ⟨x,y⟩
  exact (Pos.pair N l s).choices.disjoint i ⟨of_decide_eq_true x,of_decide_eq_true y⟩

def permitsAt (s : Bool) (v : Book.Vertex N l) (z : XY N) :=
  available N l s (planAt N l s v z) (side N s z)

def coordinates (v : Book.Vertex N l) (z : XY N) : (j : Key) → SymbolAt N j
  | (false,false) => if v = .x then z.1.1 else 0
  | (false,true) => if v = .x then z.2.1 else 0
  | (true,false) => if v = .y then z.1.2 else 0
  | (true,true) => if v = .y then z.2.2 else 0

def body : Body N l := fun a z j => match j with
  | none => packet N l a z
  | some (.inl i) => coordinates N l (owner N l a) z i
  | some (.inr s) => permitsAt N l s (owner N l a) z

variable (u : Input N l)

theorem at_owner (v : Book.Vertex N l)
    (h : atNode N l (card N l (body N l) u) v) :
    owner N l (addressOf N l u) = v := by
  change addressOf N l u = code N l (.vertex v) at h
  rw [h,owner_code]
  rfl

theorem at_bit (v : Book.Vertex N l) (w : Book.Wire N l)
    (h : atNode N l (card N l (body N l) u) v) (hw : (net N l).incident v w) :
    bit N l (card N l (body N l) u) w ↔ signal N l u.1 w :=
  received N l (addressOf N l u) u.1 w (by rw [at_owner N l u v h]; exact hw)

theorem valid_vertices : vertices N l (card N l (body N l) u) := by
  refine ⟨fun h => ?_,fun h => ?_,fun t h => ?_⟩
  · have a := at_owner N l u .x h
    constructor <;> intro t
    · refine (at_bit N l u .x (.horizontal t) h (.inl rfl)).trans ?_
      simp [signal,VertexTests.value,VertexTests.field,card,body,a,coordinates]
    · refine (at_bit N l u .x (.col t) h (.inl rfl)).trans ?_
      simp [signal,VertexTests.value,VertexTests.field,card,body,a,coordinates]
      rfl
  · have a := at_owner N l u .y h
    constructor <;> intro t
    · refine (at_bit N l u .y (.vertical t) h (.inl rfl)).trans ?_
      simp [signal,VertexTests.value,VertexTests.field,card,body,a,coordinates]
    · refine (at_bit N l u .y (.row t) h (.inl rfl)).trans ?_
      simp [signal,VertexTests.value,VertexTests.field,card,body,a,coordinates]
      rfl
  · exact (at_bit N l u _ (.product t) h (.inl rfl)).trans (and_congr
      (at_bit N l u _ (.col t) h (.inr rfl)).symm (at_bit N l u _ (.row t) h (.inr rfl)).symm)

theorem valid_runs : runLegal N l (card N l (body N l) u) := by
  constructor
  · intro t h e
    have yes := (at_bit N l u _ (.horizontal (.inr t)) h (.inr rfl)).mp e
    change exclusive (permitsAt N l true (owner N l (addressOf N l u)) u.1)
    rw [at_owner N l u _ h,permitsAt,planAt,chooseMode,ite_eq_left yes]
    exact split_flags N l true _
  · intro t h e
    have yes := (at_bit N l u _ (.vertical (.inr t)) h (.inr rfl)).mp e
    change exclusive (permitsAt N l false (owner N l (addressOf N l u)) u.1)
    rw [at_owner N l u _ h,permitsAt,planAt,chooseMode,ite_eq_left yes]
    exact split_flags N l false _

theorem valid_card : acceptance N l (Values N) (legal N l) (card N l (body N l) u) :=
  ⟨rfl,fun _ _ => rfl,valid_vertices N l u,valid_runs N l u⟩

end
end QuarterTurns.Circuit.Layout.Forward
