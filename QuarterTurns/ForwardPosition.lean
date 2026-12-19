import QuarterTurns.ForwardRespect

/-! The two outputs of a position square use a common displacement.
A seed's observed colour is independent of every clock. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests PositionSeed Blocks
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) (s j : Bool)

abbrev KeyPair := Sq (Pos.alphabet N l s j)
abbrev Tone := Pos.Tone N l s j

def key (u : Input N l) : KeyPair N l s j := u.2.1 (.inl (Pos.priv s j))

def tone (u : Input N l) : Tone N l s j :=
  (u.2.2 (Pos.left N l s j),u.2.2 (Pos.right N l s j))

def chosen (u : Input N l) :=
  planAt N l s (owner N l (addressOf N l u)) u.1

def indexAtSide (u : Input N l) := side N s u.1

def observe (E : Pattern N l s) (v : Digit (Pos.period N s)) :
    ∀ j, KeyPair N l s j → Tone N l s j
  | false,k => useful (E.L 0) E.src (Pos.pair N l s).P v k.1 k.2
  | true,k => useful (E.R 0) E.src (Pos.pair N l s).Q v k.1 k.2

def observed (u : Input N l) :=
  observe N l s (chosen N l s u) (indexAtSide N l s u) j (key N l s j u)

def displacement (E : Pattern N l s) (v : Digit (Pos.period N s))
    (a : Tone N l s false) (c : Tone N l s true) :=
  E.dst.symm ((E.L c.1).move a.1 (E.src v)) - v

def delta (u : Input N l) :=
  displacement N l s (chosen N l s u) (indexAtSide N l s u)
    (tone N l s false u) (tone N l s true u)

def outputs (E : Pattern N l s) (v : Digit (Pos.period N s)) :
    ∀ j, KeyPair N l s j → Tone N l s j → KeyPair N l s j
  | false,k,t =>
    let P := (Pos.pair N l s).P
    ((E.L 0).privateOut P (E.src v) k.1 t,P.symm (advance t (P k.2)))
  | true,k,t =>
    let Q := (Pos.pair N l s).Q
    ((E.R 0).privateOut Q (E.src v) k.1 t,Q.symm (advance t (Q k.2)))

def privateOut (u : Input N l) :=
  outputs N l s (chosen N l s u) (indexAtSide N l s u) j (key N l s j u) (tone N l s j u)

theorem inactive (E : Pattern N l s) (v : Digit (Pos.period N s))
    (no : available N l s E v j ≠ true) (k k' : KeyPair N l s j) (h : k.2 = k'.2) :
    observe N l s E v j k = observe N l s E v j k' := by
  cases j
  · have ne : ¬ E.firstLive v := fun e => no (decide_eq_true e)
    have empty := fun a => ((E.activity (Pos.pair N l s).P (Pos.pair N l s).Q v
      0 0 k'.2 a).1.not.mpr ne)
    rw [observe,observe,h]
    exact by_contra fun diff => empty 0 ⟨k.1,k'.1,diff⟩
  · have ne : ¬ E.secondLive v := fun e => no (decide_eq_true e)
    have empty := fun a => ((E.activity (Pos.pair N l s).P (Pos.pair N l s).Q v
      0 0 a k'.2).2.not.mpr ne)
    rw [observe,observe,h]
    exact by_contra fun diff => empty 0 ⟨k.1,k'.1,diff⟩

theorem plain (v w : Digit (Pos.period N s)) (k : KeyPair N l s j) (t : Tone N l s j)
    (a : Tone N l s false) (c : Tone N l s true) :
    let E := recipe N l s .plain
    observe N l s E v j k = observe N l s E w j k ∧
    outputs N l s E v j k t = outputs N l s E w j k t ∧
    displacement N l s E v a c = displacement N l s E w a c := by
  intro E
  refine ⟨?_,?_,?_⟩
  · cases j <;> rfl
  · cases j <;> rfl
  · change v - v = w - w
    rw [sub_self,sub_self]

end
end QuarterTurns.Circuit.Layout.Forward
