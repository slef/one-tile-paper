import QuarterTurns.ForwardAux

/-! The outputs of every channel occupy disjoint physical ports.
Unassigned ports may be filled with zero. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical

section
variable {I J : Type} (V : J → Type) [∀ j, Zero (V j)] (p : I → J)
    (d : ∀ i, V (p i))

def fill (j : J) : V j :=
  if h : ∃ i, p i = j then h.choose_spec ▸ d h.choose else 0

theorem fill_at (hp : Injective p) (i : I) : fill V p d (p i) = d i := by
  have h : ∃ k, p k = p i := ⟨i,rfl⟩
  rw [fill,dite_eq_left h]
  have transport (k : I) (e : p k = p i) : (e ▸ d k : V (p i)) = d i := by
    have := hp e
    subst k
    rfl
  exact transport _ _

end

variable (N : ℕ) (l : List Shape)
abbrev Role := (Bool × Bool × Bool) ⊕ (Names N l × Bool × Fin 3) ⊕ (Book.Axis N l × Fin 3)

def whereAt : Role N l → Ports N l
  | .inl (s,j,false) => Pos.left N l s j
  | .inl (s,j,true) => Pos.right N l s j
  | .inr (.inl (i,j,0)) => firstPort N l i j
  | .inr (.inl (i,j,1)) => secondPort N l i j
  | .inr (.inl (i,j,2)) => privatePort N l i j
  | .inr (.inr (i,0)) => smallPort N l i
  | .inr (.inr (i,1)) => bigPort N l i
  | .inr (.inr (i,2)) => digitPort N l i

theorem apart : Injective (whereAt N l) := by
  rintro (⟨a,b,c⟩|⟨i,j,k⟩|⟨i,k⟩) (⟨x,y,z⟩|⟨u,v,w⟩|⟨u,w⟩)
  · cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;>
      simp [whereAt,Pos.left,Pos.right]
  · cases c <;> fin_cases w <;> simp [whereAt,Pos.left,Pos.right,firstPort,secondPort,privatePort]
  · cases c <;> fin_cases w <;> simp [whereAt,Pos.left,Pos.right,smallPort,bigPort,digitPort]
  · cases z <;> fin_cases k <;> simp [whereAt,Pos.left,Pos.right,firstPort,secondPort,privatePort]
  · cases j <;> cases v <;> fin_cases k <;> fin_cases w <;>
      simp [whereAt,firstPort,secondPort,privatePort]
  · cases j <;> fin_cases k <;> fin_cases w <;>
      simp [whereAt,firstPort,secondPort,privatePort,smallPort,bigPort,digitPort]
  · cases z <;> fin_cases k <;> simp [whereAt,Pos.left,Pos.right,smallPort,bigPort,digitPort]
  · cases v <;> fin_cases k <;> fin_cases w <;>
      simp [whereAt,firstPort,secondPort,privatePort,smallPort,bigPort,digitPort]
  · fin_cases k <;> fin_cases w <;> simp [whereAt,smallPort,bigPort,digitPort]

def emit (u : Input N l) : ∀ i, Value N l (whereAt N l i)
  | .inl (s,j,false) => (observed N l s j u).1
  | .inl (s,j,true) => (observed N l s j u).2
  | .inr (.inl (i,j,0)) => (controlView N l i j u).2.1.1
  | .inr (.inl (i,j,1)) => (controlView N l i j u).2.1.2
  | .inr (.inl (i,j,2)) => (controlView N l i j u).2.2
  | .inr (.inr (i,0)) => (compareView N l i u).2.1.1
  | .inr (.inr (i,1)) => (compareView N l i u).2.1.2
  | .inr (.inr (i,2)) => (compareView N l i u).2.2

def outputAt (u : Input N l) : D N l :=
  fill (Value N l) (whereAt N l) (emit N l u)

theorem output_eq (u : Input N l) (i : Role N l) :
    outputAt N l u (whereAt N l i) = emit N l u i :=
  fill_at _ _ _ (apart N l) i

def placeKey (u : Bool × Bool) := Pos.priv u.1 u.2

theorem key_inj : Injective placeKey := by
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> simp [placeKey,Pos.priv]

abbrev PairAt (j : Layout.Private) := Sq (Pos.width N l j)

def highs (u : Input N l) : Low N l
  | .inl j => fill (PairAt N l) placeKey (fun t => privateOut N l t.1 t.2 u) j
  | .inr none => ((controlView N l none false u).1,0)
  | .inr (some i) => ((compareView N l i u).1,(controlView N l (some i) false u).1)

def assemble (u : Input N l) : Pack N l where
  beta := highs N l u
  colour := outputAt N l u
  delta := (delta N l false u,delta N l true u)

theorem high_key (u : Input N l) (s j : Bool) :
    (assemble N l u).beta (.inl (Pos.priv s j)) = privateOut N l s j u :=
  fill_at (PairAt N l) placeKey (fun t => privateOut N l t.1 t.2 u) key_inj (s,j)

theorem displays [NeZero N] : Displays N l (assemble N l) := by
  intro s j u
  exact Prod.ext (output_eq N l u (.inl (s,j,false))) (output_eq N l u (.inl (s,j,true)))

end
end QuarterTurns.Circuit.Layout.Forward
