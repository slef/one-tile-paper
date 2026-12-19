import QuarterTurns.Requests
import Mathlib.Tactic.DeriveFintype

/-! The finite incidence diagram of Section 5. There are three wires per
bar and one per coordinate test. The opposite ends have independent
labels constrained by the address comparisons. -/
namespace QuarterTurns.Circuit
open Address.Network Grid Read

inductive Vertex (H J I : Type)
  | x | y | common
  | horizontal : H → Vertex H J I
  | vertical : J → Vertex H J I
  | bar : I → Vertex H J I
deriving Fintype

inductive Wire (H J I : Type)
  | horizontal : H → Wire H J I
  | vertical : J → Wire H J I
  | col : I → Wire H J I
  | row : I → Wire H J I
  | product : I → Wire H J I
deriving Fintype

def network {H J I : Type} : Address.Network (Vertex H J I) (Wire H J I) where
  left
    | .horizontal _ | .col _ => .x
    | .vertical _ | .row _ => .y
    | .product i => .bar i
  right
    | .horizontal t => .horizontal t
    | .vertical t => .vertical t
    | .col i | .row i => .bar i
    | .product _ => .common
  ne := by intro w; cases w <;> simp

abbrev Nodes (N p q : ℕ) (l : List Shape) := Vertex (Ask N p) (Ask N q) (Rows l)
abbrev Wires (N p q : ℕ) (l : List Shape) := Wire (Ask N p) (Ask N q) (Rows l)
abbrev Axes (N p q : ℕ) (l : List Shape) := Ax (Nodes N p q l) (Wires N p q l)

structure Labels (N p q : ℕ) (l : List Shape) where
  X : ZMod N → ZMod N
  Y : ZMod N → ZMod N
  P : ZMod p → ZMod p
  Q : ZMod q → ZMod q
  u : Answers N p
  v : Answers N q
  bar : Cell → Rows l → Prop × Prop
  common : Cell → Rows l → Prop

variable {N p q : ℕ} {l : List Shape} [Fact p.Prime] [Fact q.Prime]

namespace Labels
variable (s : Labels N p q l)

def send (z : Cell) : Wires N p q l → Prop
  | .horizontal t => ask s.X s.P t z.1
  | .vertical t => ask s.Y s.Q t z.2
  | .col t => column t.val (s.X z.1)
  | .row t => Grid.row t.val (s.Y z.2)
  | .product t => (s.bar z t).1 ∧ (s.bar z t).2

def receive (z : Cell) : Wires N p q l → Prop
  | .horizontal t => s.u t z.1
  | .vertical t => s.v t z.2
  | .col t => (s.bar z t).1
  | .row t => (s.bar z t).2
  | .product t => s.common z t

def Valid (D : Axes N p q l → Type) [∀ i, Zero (D i)] [∀ i, One (D i)] :=
  Check q s.u ∧ Check p s.v ∧ network.Routed D s.send s.receive ∧
  (∀ t, ∃ U, Respects (fun z => s.bar z t) U) ∧ ∃ U, Respects s.common U

variable {D : Axes N p q l → Type} [∀ i, Zero (D i)] [∀ i, One (D i)]

theorem recover (h : s.Valid D) :
    Coordinates.Axis p q s.X ∧ Coordinates.Axis q p s.Y ∧ s.common = label l s.X s.Y := by
  have eq (z : Cell) (w : Wires N p q l) := congrFun (congrFun (network.equal h.2.2.1) z) w
  have hu : ask s.X s.P = s.u := by
    funext t i
    exact eq (i,0) (.horizontal t)
  have hv : ask s.Y s.Q = s.v := by
    funext t i
    exact eq (0,i) (.vertical t)
  refine ⟨check_axis _ s.P (hu.symm ▸ h.1),check_axis _ s.Q (hv.symm ▸ h.2.1),?_⟩
  funext z t
  exact (eq z (.product t)).symm.trans
    (congrArg₂ And (eq z (.col t)).symm (eq z (.row t)).symm)

theorem decode [NeZero N] (size : Sizes N p q) (h : s.Valid D)
    {B : Set (Bool × Cell)} (tile : Respects s.common B) :
    ∃ U, Respects (Rectangles.word (N,l)) U ∧
      ∀ n, Periodic.Repeats n B → Periodic.Repeats n U := by
  obtain ⟨hx,hy,eq⟩ := s.recover h
  exact Grid.decode size ⟨s.X,s.Y,hx,hy,B,eq ▸ tile⟩

end Labels
def standard (N p q : ℕ) [Fact p.Prime] [Fact q.Prime] (l : List Shape) : Labels N p q l where
  X := id
  Y := id
  P := id
  Q := id
  u := ask id id
  v := ask id id
  bar := fun z t => BarVertex.pair N t.val z
  common := label l (@id (ZMod N)) id

theorem matching :
    (standard N p q l).send = (standard N p q l).receive := by
  funext z w
  cases w <;> rfl

theorem sufficient (v : Nodes N p q l) {Y : Type} {f : Cell → Y}
    (plane : ∃ U, Respects f U)
    (read : ∀ z z', f z = f z' → ∀ w, network.incident v w →
      (standard N p q l).send z w = (standard N p q l).send z' w) :
    ∃ U, Respects (network.visible v (standard N p q l).send) U := by
  obtain ⟨U,h⟩ := plane
  refine ⟨U,h.factor ?_⟩
  intro z z' e
  funext w
  unfold visible
  by_cases hv : network.incident v w
  · rw [read z z' e w hv]
  · simp [hv]

theorem planes (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (bars : ∀ t : Rows l, ∃ U, Respects (BarVertex.pair N t.val) U)
    (common : ∃ U, Respects (label l (@id (ZMod N)) id) U) :
    network.Planes (standard N p q l).send := by
  intro v
  cases v with
  | x | horizontal =>
    apply sufficient _ (Coordinates.along id)
    rintro ⟨x,y⟩ ⟨x',y'⟩ (rfl : x = x') w h
    cases w <;> first | rfl | simp [incident,network] at h
  | y | vertical =>
    apply sufficient _ (Coordinates.across id)
    rintro ⟨x,y⟩ ⟨x',y'⟩ (rfl : y = y') w h
    cases w <;> first | rfl | simp [incident,network] at h
  | common =>
    apply sufficient _ common
    intro z z' e w h
    cases w <;> simp [incident,network] at h
    exact congrFun e _
  | bar t =>
    apply sufficient _ (bars t)
    intro z z' e w h
    cases w <;> simp [incident,network] at h <;> subst_vars
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
    · exact congrArg (fun x : Prop × Prop => x.1 ∧ x.2) e

variable [NeZero N] {D : Axes N p q l → Type} [∀ i, Zero (D i)] [∀ i, One (D i)]
    [∀ i, NeZero (1 : D i)]

theorem valid (size : Sizes N p q)
    (bars : ∀ t : Rows l, ∃ U, Respects (BarVertex.pair N t.val) U)
    (common : ∃ U, Respects (Rectangles.word (N,l)) U) :
    (standard N p q l).Valid D := by
  rw [← identity_label] at common
  refine ⟨canonical size.hp size.rp size.rq,canonical size.hq size.rq size.rp,?_,bars,common⟩
  rw [← matching]
  exact network.route (planes p q bars common)

theorem iff_valid (size : Sizes N p q) (large : 6 ≤ N) (div : 3 ∣ N)
    (bars : ∀ t : Rows l, ∃ U, Respects (BarVertex.pair N t.val) U) :
    Rectangles.Problem (N,l) ↔ ∃ s : Labels N p q l, s.Valid D := by
  constructor
  · exact fun h => ⟨_,valid size bars h.2.2⟩
  · rintro ⟨s,h⟩
    obtain ⟨B,hB⟩ := h.2.2.2.2
    obtain ⟨U,hu,_⟩ := s.decode size h hB
    exact ⟨large,div,U,hu⟩

end QuarterTurns.Circuit
