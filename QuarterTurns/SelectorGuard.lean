import QuarterTurns.PositionGuard

/-! The first seed can vary at a selector vertex only for a true
selector bit. Realize its forced variation on the chosen bar plane
by the Chinese remainder theorem. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Position Guard Channel Lift Bundle Copies Book
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
attribute [local simp] Layout.high_zero
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

def along (s : Bool) (i : ℤ) : Cell := if s then (0,i) else (i,0)

omit [NeZero N] in
private theorem chooseStep {p q : ℕ} (cp : p.Coprime (N*q)) (cq : N.Coprime q)
    (v : ZMod p) : ∃ i : ℤ, (i : ZMod N) = 0 ∧ (i : ZMod p) = -v ∧ (i : ZMod q) = 0 := by
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective (-v)
  obtain ⟨i,hi,h⟩ := Layers.crt cp j 0
  have cop : (N : ℤ).natAbs.Coprime (q : ℤ).natAbs := by simpa
  rw [Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul cop] at h
  rw [← ZMod.intCast_eq_intCast_iff] at hi
  simp only [← ZMod.intCast_eq_intCast_iff,Int.cast_zero] at h
  exact ⟨i,h.1,hi.trans hj,h.2⟩

theorem on_line (s : Bool) (r : A N l) (v : Digit (Pos.period N s)) :
    ∃ i : ℤ, pos N l r 0 - Pos.line N l s v = pos N l r (along s i) := by
  have h := Core.standard N (NeZero.pos _)
  cases s
  · obtain ⟨i,hN,hp,hq⟩ := chooseStep N (h.cp.symm.mul_right h.pq) h.cq v
    refine ⟨i,?_⟩
    simp [pos,Pos.line,expand,along,Core.plane,reduce,P,Q,hN,hp,hq]
  · obtain ⟨i,hN,hq,hp⟩ := chooseStep N (h.cq.symm.mul_right h.pq.symm) h.cp v
    refine ⟨i,?_⟩
    simp [pos,Pos.line,expand,along,Core.plane,reduce,P,Q,hN,hp,hq]

def selector : (s : Bool) → Digit (Pos.period N s) → Book.Wire N l
  | false,h => .horizontal (.inl h)
  | true,h => .vertical (.inl h)

def Hits (b : Cell → Book.Wire N l → Prop) :=
  ∀ s h, ∃ i, b (along s i) (selector N l s h)

def forbid (s : Bool) (m : Message N l) :=
  ∃ h, m.1 = code N l (.vertex ((net N l).right (selector N l s h))) ∧
    m.2 (selector N l s h,false) ≠ true

abbrev Ban := Σ s : Bool, {m : Message N l // forbid N l s m}

def privateLine (s : Bool) :=
  let k := (Pos.seed N l s false).key
  lines (twice N l) k (map_neg k) (map_zero k)

def restrict (g : Ban N l) : Request N l :=
  Guard.seedRequest (L := lab N l (Labels N l)) (primary N l)
    (privateLine N l g.1) (Pos.seed N l g.1 false).colour
    (.inl none) (Book.field N l) g.2.val

def selectors : Request N l := fun a d => ∀ g, restrict N l g a d

theorem implement_selectors : Implemented N l (Labels N l) (selectors N l) := by
  intro f
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  refine ⟨Constraint.all (req := restrict N l) (fun g => ?_)⟩
  exact Guard.seedConstraint f inj rot (primary N l)
    (privateLine N l g.1) (Pos.seed N l g.1 false).colour
    (.inl none) (Book.field N l) g.2.val (by simp [Book.field]) (Pos.seed N l g.1 false).onto

def selected : Request N l := fun a d => quiet N l a d ∧ selectors N l a d

theorem hits {b : Cell → Book.Wire N l → Prop}
    (given : Delivery N l (Values N) (legal N l)
      (additional N l (firing N l (selected N l))) b) : Hits N l b := by
  obtain ⟨r,atV,eq,_,_,a,d,loc,⟨_,⟨_,test⟩,act⟩,live,dep,hr⟩ := given
  intro s h
  let j := selector N l s h
  let v := (net N l).right j
  obtain ⟨t,active⟩ := act s false (pos N l (loc v) 0)
  obtain ⟨i,hi⟩ := on_line N l s (loc v) t
  rw [hi] at active
  let z := along s i
  refine ⟨i,(eq v z j (.inr rfl)).mp ?_⟩
  by_contra no
  have addr := (atV v z).2
  rw [hr] at addr no
  let m := message N l (Values N) (a (pos N l (loc v) z))
  have ban : forbid N l s m := ⟨h,addr,no⟩
  have fixed := enabled N l (privateLine N l s) dep live
    (test ⟨s,m,ban⟩) (pos N l (loc v) z) rfl
  obtain ⟨x,y,diff⟩ := active
  exact diff ((fixed (lift x)).trans (fixed (lift y)).symm)

end
end QuarterTurns.Circuit.Layout.VertexTests
