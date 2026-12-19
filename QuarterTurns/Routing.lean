import QuarterTurns.Lines
import QuarterTurns.Coordinates

/-! A wire uses two private four-edge paths, one in each direction.
The forward construction supplies a respecting bar plane at every
address, including internal path nodes and unused addresses. -/
namespace QuarterTurns.Address
open Node Read Lift Function

structure Network (V W : Type) where
  left : W → V
  right : W → V
  ne : ∀ w, left w ≠ right w

namespace Network
variable {V W : Type} (G : Network V W)

abbrev Dir (W : Type) := W × Bool
abbrev Ax (V W : Type) := Axis V (Dir W)

def paths : Links V (Dir W) where
  src := fun e => if e.2 then G.right e.1 else G.left e.1
  dst := fun e => if e.2 then G.left e.1 else G.right e.1
  distinct := by
    rintro ⟨w,_|_⟩
    · exact G.ne w
    · exact (G.ne w).symm

def incident (v : V) (w : W) := G.left w = v ∨ G.right w = v

def visible (v : V) (a : Cell → W → Prop) (z : Cell) (w : W) :=
  G.incident v w ∧ a z w

def Planes (a : Cell → W → Prop) :=
  ∀ v, ∃ U, Respects (G.visible v a) U

variable {D : Ax V W → Type} [∀ i, Zero (D i)] [∀ i, One (D i)] [∀ i, NeZero (1 : D i)]

def Routed (D : Ax V W → Type) [∀ i, Zero (D i)] [∀ i, One (D i)]
    (a b : Cell → W → Prop) :=
  ∃ (bit : Cell → Dir W → Node V (Dir W) → Prop)
    (live : Cell → Ax V W → Point D → Prop),
    (∀ z e, (bit z e (vertex (G.left e.1)) ↔ a z e.1) ∧
      (bit z e (vertex (G.right e.1)) ↔ b z e.1)) ∧
    (∀ z, G.paths.Permitted D (bit z) (live z)) ∧
    ∀ x : Point D, ∃ U, Respects (fun z i => live z i x) U

variable {a b : Cell → W → Prop}

omit [∀ i, NeZero (1 : D i)] in
theorem equal (h : G.Routed D a b) : a = b := by
  obtain ⟨bit,live,ends,valid,_⟩ := h
  funext z w
  have f := G.paths.implies (valid z) (w,false)
  have g := G.paths.implies (valid z) (w,true)
  exact propext ⟨fun h => (ends z (w,false)).2.mp (f ((ends z (w,false)).1.mpr h)),
    fun h => (ends z (w,true)).1.mp (g ((ends z (w,true)).2.mpr h))⟩

def owner : Node V (Dir W) → V
  | vertex v => v
  | enter e | middle e | leave e => G.left e.1

theorem at_ends (p : Edge (Dir W)) :
    G.incident (G.owner (G.paths.start p)) p.1.1 ∧
    G.incident (G.owner (G.paths.finish p)) p.1.1 := by
  rcases p with ⟨⟨w,k⟩,j⟩
  cases k <;> fin_cases j <;> simp [incident,paths,Links.start,Links.finish,owner]

theorem local_plane (h : G.Planes a) (x : Point D) :
    ∃ U, Bijective (points 1 U) ∧ ∀ u ∈ U, ∀ j,
      G.paths.Local x (fun e => a (barPoint 1 u j) e.1) (fun e => a u.2 e.1) := by
  by_cases used : ∃ v, x = G.paths.code D v
  · obtain ⟨v,rfl⟩ := used
    obtain ⟨U,hu⟩ := h (G.owner v)
    refine ⟨U,hu.1,fun u mem j p ep => ?_⟩
    have inc : G.incident (G.owner v) p.1.1 := by
      rcases ep with e|e
      · rw [G.paths.embedded e]; exact (G.at_ends p).1
      · rw [G.paths.embedded e]; exact (G.at_ends p).2
    have eq := congrFun (hu.2 u mem j) p.1.1
    simpa only [visible,inc,true_and] using Iff.of_eq eq
  · obtain ⟨U,hu⟩ := Coordinates.along (fun _ => ())
    refine ⟨U,hu.1,?_⟩
    rintro _ _ _ p (ep|ep) <;> exact (used ⟨_,ep⟩).elim

theorem route (h : G.Planes a) : G.Routed D a a := by
  let value := fun (z : Cell) (e : Dir W) => a z e.1
  refine ⟨fun z e _ => value z e,fun z => G.paths.activate (value z),
    fun _ _ => ⟨Iff.rfl,Iff.rfl⟩,fun z => G.paths.permitted (value z),?_⟩
  intro x
  obtain ⟨U,tile,loc⟩ := G.local_plane h x
  exact ⟨U,tile,fun u hu j => funext (fun i => propext (G.paths.local_active (loc u hu j) i))⟩

end Network
end QuarterTurns.Address
