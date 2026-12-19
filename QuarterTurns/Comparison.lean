import QuarterTurns.Lines
import QuarterTurns.Seed

/-! A comparison channel has three outputs. Its colour, private digit
and high address digit are all local to the two endpoints. -/
namespace QuarterTurns.Address
open Function Blocks Seed

structure Table (D A B K : Type) where
  tag : D → K → A × B
  high : D → A × B → D
  privateOut : D → K → A × B → K

namespace Table
variable {D A B K V I J : Type} [AddCommGroup A] [AddCommGroup B]

def Valid (T : Table D A B K) :=
  ∀ (C : Clock A B) (s : A × B),
    Bijective (fun p : D × (A × B) × K =>
      let t := s-C.ρ p.2.1
      (T.high p.1 t,C.e p.2.1 + T.tag p.1 p.2.2,T.privateOut p.1 p.2.2 t))

def view (T : Table D A B K) (v : D) (s : A × B) (k : K) :=
  (T.high v s,T.tag v k,T.privateOut v k s)

def make (L : Layout V A) (src dst : D ≃ V) (P : K ≃ Slot I J A B) : Table D A B K where
  tag v := L.colour P (src v)
  high v t := dst.symm (L.move t.1 (src v))
  privateOut v := L.privateOut P (src v)

theorem valid [Fintype D] [Fintype A] [Fintype B] [Fintype K]
    (L : Layout V A) (src dst : D ≃ V) (P : K ≃ Slot I J A B) :
    (make L src dst P).Valid :=
  fun C s => L.auxiliary C s P src dst

end Table

namespace Links
open scoped Classical
noncomputable section
variable {V E : Type} {D : Axis V E → Type}
    [∀ i, Zero (D i)] [∀ i, One (D i)] [∀ i, NeZero (1 : D i)]
    (L : Links V E) (i : Axis V E) {A B K I J R : Type} [AddCommGroup A] [AddCommGroup B]
    (e : D i ≃ Option (R × A)) (P : K ≃ Slot I J A B)

def assignedTo (x : Point D) (p : Edge E) := L.axis p = i ∧ L.On p x

def cue (x : Point D) : Option (Edge E) :=
  if h : ∃ p, L.assignedTo i x p then some h.choose else none

theorem cue_iff (x : Point D) (p : Edge E) : L.cue i x = some p ↔ L.assignedTo i x p := by
  unfold cue
  split
  · rename_i h
    obtain ⟨eq,hp⟩ := h.choose_spec
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun a => L.one hp a.2 (eq.trans a.1.symm)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun a => h ⟨p,a⟩)

theorem cue_same {x y : Point D} (h : Same i x y) : L.cue i x = L.cue i y := by
  have eq (p : Edge E) : L.cue i x = some p ↔ L.cue i y = some p := by
    rw [cue_iff,cue_iff]
    refine and_congr_right fun ax => ?_
    have he : Same (L.axis p) x y := ax.symm ▸ h
    exact ⟨fun a => L.same a (fun j ne => (he j ne).symm),fun a => L.same a he⟩
  cases a : L.cue i x with
  | none =>
    cases b : L.cue i y with
    | none => rfl
    | some p => exact a.symm.trans ((eq p).mpr b)
  | some p => exact ((eq p).mp a).symm

def channel (b : E → Prop) (x : Point D) : Table (D i) A B K :=
  match L.cue i x with
  | none => Table.make (everywhere _ _) (Equiv.refl _) (Equiv.refl _) P
  | some p =>
    let dst := place e (L.code D (L.start p) i)
    let src := place dst (L.code D (L.chooseEnd b p) i)
    Table.make (single R A) src dst P

omit [∀ i, NeZero (1 : D i)] in
theorem channel_valid [Fintype (D i)] [Fintype A] [Fintype B] [Fintype K]
    (b : E → Prop) (x : Point D) : (L.channel i e P b x).Valid := by
  unfold channel
  split <;> exact Table.valid _ _ _ _

theorem channel_same (b : E → Prop) {x y : Point D} (h : Same i x y) :
    L.channel i e P b x = L.channel i e P b y := by
  unfold channel
  rw [L.cue_same i h]

theorem endpoint (p : Edge E) {x : Point D} (h : L.assignedTo i x p) (b : E → Prop) :
    x i = L.code D (L.chooseEnd b p) i ↔ x = L.code D (L.chooseEnd b p) := by
  refine ⟨fun eq => funext (fun j => ?_),fun eq => congrFun eq i⟩
  by_cases ne : j = i
  · exact ne.symm ▸ eq
  · have diff : j ≠ L.axis p := by rwa [h.1]
    exact (h.2 j diff).trans (L.chosen_on b p j diff).symm

theorem active [Nontrivial A] [Nontrivial B] [Nonempty K] (b : E → Prop) (x : Point D) :
    Frame.Active ((L.channel i e P b x).tag (x i)) ↔ L.activate b i x := by
  unfold channel
  cases h : L.cue i x with
  | none =>
    refine iff_of_true (((everywhere (D i) A).active P (x i)).mpr rfl) ?_
    intro p ax onLine
    have := (L.cue_iff i x p).mpr ⟨ax,onLine⟩
    simp [h] at this
  | some p =>
    have line := (L.cue_iff i x p).mp h
    let dst := place e (L.code D (L.start p) i)
    change Frame.Active ((single R A).colour P
      (place dst (L.code D (L.chooseEnd b p) i) (x i))) ↔ _
    rw [Layout.active,chosen,L.endpoint i p line]
    exact (line.1 ▸ L.at_line b p line.2).symm

theorem local_view {b c : E → Prop} {x : Point D} (h : L.Local x b c)
    (s : A × B) (k : K) :
    (L.channel i e P b x).view (x i) s k = (L.channel i e P c x).view (x i) s k := by
  unfold channel
  cases hc : L.cue i x with
  | none => rfl
  | some p =>
    let u := L.code D (L.start p) i
    let v := L.code D (L.finish p) i
    let dst := place e u
    have same : place dst (L.code D (L.chooseEnd b p) i) (x i) =
        place dst (L.code D (L.chooseEnd c p) i) (x i) := by
      by_cases endpt : x = L.code D (L.start p) ∨ x = L.code D (L.finish p)
      · simp [chooseEnd,h p endpt]
      have line := (L.cue_iff i x p).mp hc
      have left : x i ≠ u := by
        intro eq
        apply endpt
        left
        have e := L.endpoint i p line (fun _ => False)
        simp only [chooseEnd,ite_false] at e
        exact e.mp eq
      have right : x i ≠ v := by
        intro eq
        apply endpt
        right
        have e := L.endpoint i p line (fun _ => True)
        simp only [chooseEnd,ite_true] at e
        exact e.mp eq
      have home : dst u = none := by simp [dst,place]
      have fixed := away dst u v (x i) home left right
      unfold chooseEnd
      split_ifs <;> first | rfl | exact fixed | exact fixed.symm
    simp only [Table.view,Table.make]
    rw [show dst = place e u by rfl] at same
    unfold u at same
    rw [same]

end
end Links
end QuarterTurns.Address
