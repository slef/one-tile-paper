import QuarterTurns.RunPlane

/-! Recover the selector tests and every interval and mixed probe
using a single set of vertex records and a single seed cover. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Position Guard Book Read
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

def requirements : Request N l := fun a d => selected N l a d ∧ runGuards N l a d

theorem recover_checks {b : Cell → Book.Wire N l → Prop}
    (given : Delivery N l (Values N) (legal N l)
      (additional N l (firing N l (requirements N l))) b)
    (dec : Decoded N l b) : Checked N l b := by
  obtain ⟨r,atV,eq,bars,planes,a,d,loc,⟨lock,⟨sel,test⟩,act⟩,live,dep,hr⟩ := given
  have seen := hits N l (b := b)
    ⟨r,atV,eq,bars,planes,a,d,loc,⟨lock,sel,act⟩,live,dep,hr⟩
  apply checked_of_runs N l dec seen
  have hor (t : ZMod (P N) ⊕ ZMod N) :
      Probe.Test (Q N) (fun x => b (x,0) (.horizontal (.inr t))) := by
    let v : Book.Vertex N l := .horizontal (.inr t)
    have wire (z : Cell) : bit N l (r v z) (.horizontal (.inr t)) ↔
        b (z.1,0) (.horizontal (.inr t)) :=
      (eq v z _ (.inr rfl)).trans (dec.horizontal z _)
    refine probe_at N l test live dep act true (loc v) _ ?_ ?_
    · intro x y h
      rw [← hr]
      exact (atV v (x,y)).1.2.1 t (atV v (x,y)).2 ((wire (x,y)).mpr h)
    · obtain ⟨U,hu⟩ := bars v
      refine ⟨U,hu.factor ?_⟩
      intro z w e
      change (b (z.1,0) _,flags N l (a (pos N l (loc v) z)) true) =
        (b (w.1,0) _,flags N l (a (pos N l (loc v) w)) true)
      rw [← hr,← hr,← wire z,← wire w,e]
  have ver (t : ZMod (Q N) ⊕ ZMod N) :
      Probe.Test (P N) (fun y => b (0,y) (.vertical (.inr t))) := by
    let v : Book.Vertex N l := .vertical (.inr t)
    have wire (z : Cell) : bit N l (r v z) (.vertical (.inr t)) ↔
        b (0,z.2) (.vertical (.inr t)) :=
      (eq v z _ (.inr rfl)).trans (dec.vertical z _)
    refine probe_at N l test live dep act false (loc v) _ ?_ ?_
    · intro x y h
      rw [← hr]
      exact (atV v (y,x)).1.2.2 t (atV v (y,x)).2 ((wire (y,x)).mpr h)
    · obtain ⟨U,hu⟩ := bars v
      refine ⟨_,Move.swap.respects hu ?_⟩
      intro z w e
      change r v z.swap = r v w.swap at e
      change (b (0,z.swap.2) _,flags N l (a (pos N l (loc v) z.swap)) false) =
        (b (0,w.swap.2) _,flags N l (a (pos N l (loc v) w.swap)) false)
      rw [← hr,← hr,← wire z.swap,← wire w.swap,e]
  exact ⟨⟨fun h => hor (.inl h),fun h => hor (.inr h)⟩,
    ⟨fun h => ver (.inl h),fun h => ver (.inr h)⟩⟩

end
end QuarterTurns.Circuit.Layout.VertexTests
