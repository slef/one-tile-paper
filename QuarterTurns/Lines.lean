import QuarterTurns.Address
import QuarterTurns.Read

/-! Address comparisons on the entire product of the axis alphabets.
An assigned line selects one endpoint. All positions are active on an
unused line. Only the two endpoints see the choice of transmitted bit. -/
namespace QuarterTurns.Address
open Function Node
open scoped Classical
variable {V E : Type} {D : Axis V E → Type}
    [∀ i, Zero (D i)] [∀ i, One (D i)] [∀ i, NeZero (1 : D i)]

abbrev Point (D : Axis V E → Type) := ∀ i, D i

def Same (i : Axis V E) (x y : Point D) := ∀ j, j ≠ i → x j = y j

namespace Links
variable (L : Links V E)

def On (p : Edge E) (x : Point D) := Same (L.axis p) x (L.code D (L.start p))

def Permitted (D : Axis V E → Type) [∀ i, Zero (D i)] [∀ i, One (D i)]
    (bit : E → Node V E → Prop) (live : Axis V E → Point D → Prop) :=
  (∀ i x, ∃ y, Same i y x ∧ live i y) ∧
  ∀ p x, L.On p x → live (L.axis p) x → L.Allowed D bit p (x (L.axis p))

theorem other (p : Edge E) : L.On p (L.code D (L.finish p)) := by
  intro i hi
  exact ((L.code_eq _ _ i).mpr ((L.varies p i).mpr hi)).symm

omit [∀ i, NeZero (1 : D i)] in
theorem same {p : Edge E} {x y : Point D} (h : L.On p x)
    (e : Same (L.axis p) y x) : L.On p y :=
  fun i ne => (e i ne).trans (h i ne)

theorem one {p q : Edge E} {x : Point D} (a : L.On p x) (b : L.On q x)
    (eq : L.axis p = L.axis q) : p = q :=
  L.assigned p q eq fun i ne => (b i (eq ▸ ne)).symm.trans (a i ne)

omit [∀ i, NeZero (1 : D i)] in
theorem implies {bit : E → Node V E → Prop} {live : Axis V E → Point D → Prop}
    (h : L.Permitted D bit live) (e : E) :
    bit e (vertex (L.src e)) → bit e (vertex (L.dst e)) := by
  choose x line act using fun p => h.1 (L.axis p) (L.code D (L.start p))
  exact L.transmit bit (fun p t => t = x p (L.axis p))
    (fun p => ⟨_,rfl⟩) (by rintro p _ rfl; exact h.2 p _ (line p) (act p)) e

noncomputable def chooseEnd (b : E → Prop) (p : Edge E) :=
  if b p.1 then L.finish p else L.start p

def activate (b : E → Prop) (i : Axis V E) (x : Point D) :=
  ∀ p, L.axis p = i → L.On p x → x = L.code D (L.chooseEnd b p)

theorem chosen_on (b : E → Prop) (p : Edge E) :
    L.On p (L.code D (L.chooseEnd b p)) := by
  unfold chooseEnd
  split
  · exact L.other p
  · exact fun _ _ => rfl

theorem at_line (b : E → Prop) (p : Edge E) {x : Point D} (onLine : L.On p x) :
    L.activate b (L.axis p) x ↔ x = L.code D (L.chooseEnd b p) := by
  refine ⟨fun h => h p rfl onLine,?_⟩
  intro eq q ax hq
  rw [L.one hq onLine ax]
  exact eq

theorem permitted (b : E → Prop) :
    L.Permitted D (fun e _ => b e) (L.activate b) := by
  constructor
  · intro i x
    by_cases h : ∃ p, L.axis p = i ∧ L.On p x
    · obtain ⟨p,rfl,hp⟩ := h
      have onLine := L.chosen_on (D := D) b p
      exact ⟨_,fun j ne => (onLine j ne).trans (hp j ne).symm,(L.at_line b p onLine).mpr rfl⟩
    · exact ⟨x,fun _ _ => rfl,fun p a t => (h ⟨p,a,t⟩).elim⟩
  · intro p x onLine live
    rw [(L.at_line _ _ onLine).mp live]
    by_cases hb : b p.1 <;> simp [Allowed,chooseEnd,hb]

def Local (x : Point D) (b c : E → Prop) :=
  ∀ p : Edge E, x = L.code D (L.start p) ∨ x = L.code D (L.finish p) → (b p.1 ↔ c p.1)

omit [∀ i, NeZero (1 : D i)] in
theorem local_active {x : Point D} {b c : E → Prop} (h : L.Local x b c) (i : Axis V E) :
    L.activate b i x ↔ L.activate c i x := by
  unfold activate
  apply forall_congr'
  intro p
  have eq : x = L.code D (L.chooseEnd b p) ↔ x = L.code D (L.chooseEnd c p) := by
    by_cases e : x = L.code D (L.start p) ∨ x = L.code D (L.finish p)
    · simp [chooseEnd,h p e]
    · unfold chooseEnd; split_ifs <;> tauto
  simp only [eq]

end Links
end QuarterTurns.Address
