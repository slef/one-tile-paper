import QuarterTurns.ForwardSystem

/-! Route the canonical bit on each wire, exposing only incident
bits at the owner of the address. Both directions use the same bit. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Address.Network Grid
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

def signal (z : XY N) : Book.Wire N l → Prop
  | .horizontal t => answer N z.1.1 z.2.1 t
  | .vertical t => answer N z.1.2 z.2.2 t
  | .col t => column t.val z.1.1
  | .row t => row t.val z.1.2
  | .product t => column t.val z.1.1 ∧ row t.val z.1.2

def traffic (z : XY N) (e : Dir (Book.Wire N l)) := signal N l z e.1

theorem signal_cell (z : Cell) (w : Book.Wire N l) :
    signal N l (cell N z) w = (Circuit.standard N (P N) (Q N) l).send z w := by
  cases w with
  | horizontal t => rcases t with _|_|_ <;> rfl
  | vertical t => rcases t with _|_|_ <;> rfl
  | _ => rfl

def owner (a : Addr N l) : Book.Vertex N l :=
  if h : ∃ v, code N l v = a then (net N l).owner h.choose else .x

theorem owner_code (v : PathNode N l) :
    owner N l (code N l v) = (net N l).owner v := by
  have h : ∃ w, code N l w = code N l v := ⟨v,rfl⟩
  rw [owner,dite_eq_left h,(net N l).paths.embedded (D := Book.Letters N l) h.choose_spec]

def visibleAt (a : Addr N l) (z : XY N) (w : Book.Wire N l) :=
  (net N l).incident (owner N l a) w ∧ signal N l z w

def packet (a : Addr N l) (z : XY N) : Message N l :=
  (a,fun e => decide (visibleAt N l a z e.1))

theorem received (a : Addr N l) (z : XY N) (w : Book.Wire N l)
    (h : (net N l).incident (owner N l a) w) :
    (packet N l a z).2 (w,false) = true ↔ signal N l z w := by
  simp [packet,visibleAt,h]

theorem permission_of_activation (a : Addr N l) (z : XY N) (i : Book.Axis N l)
    (lit : (net N l).paths.activate (traffic N l z) i a) :
    permits N l i (packet N l a z) := by
  intro p h line
  have e : a = code N l ((net N l).paths.chooseEnd (traffic N l z) p) := lit p h line
  unfold Address.Links.chooseEnd at e
  split at e
  · rename_i yes
    refine .inr ⟨congrFun e _,?_⟩
    change decide (visibleAt N l a z p.1.1) = true
    exact decide_eq_true ⟨by rw [e,owner_code]; exact ((net N l).at_ends p).2,yes⟩
  · rename_i no
    refine .inl ⟨congrFun e _,?_⟩
    change ¬ decide (visibleAt N l a z p.1.1) = true
    exact fun eq => no (of_decide_eq_true eq).2

theorem local_of_visible {a : Addr N l} {z z' : XY N}
    (eq : visibleAt N l a z = visibleAt N l a z') :
    (net N l).paths.Local a (traffic N l z) (traffic N l z') := by
  intro p hit
  have inc : (net N l).incident (owner N l a) p.1.1 := by
    rcases hit with h|h
    · rw [show a = code N l _ from h,owner_code]
      exact ((net N l).at_ends p).1
    · rw [show a = code N l _ from h,owner_code]
      exact ((net N l).at_ends p).2
  simpa only [visibleAt,inc,true_and,traffic] using Iff.of_eq (congrFun eq p.1.1)

end
end QuarterTurns.Circuit.Layout.Forward
