import QuarterTurns.MaskRead
import QuarterTurns.ForwardFinish

/-! Any background admitting a bar partition exposes the rectangle
word and every row pair, up to a common signed coordinate change.
Their equality relations are forced by actual quotient records. -/
namespace QuarterTurns.Mask
open Function Layers Grid Lift
variable {G A B H : Type} [AddCommGroup G]
    (M : Layer G A B H) (E : Set G)

def Exposes {Y : Type} (f : Cell → Y) :=
  ∃ (base : Exact E M.offset) (a : A) (b c : Bool) (i j : ℤ),
    ∀ x y, M.record base a ((Move.signed b c i j).cell x) =
      M.record base a ((Move.signed b c i j).cell y) → f x = f y

def Decodes (d : Rectangles.Data) :=
  Exposes M E (Rectangles.word d) ∧ ∀ t : Rows d.2, Exposes M E (BarVertex.pair d.1 t.val)

theorem Exposes.respects {Y : Type} {f : Cell → Y} (h : Exposes M E f)
    (part : Partition M.d (M.π ⁻¹' E)) : ∃ U, Read.Respects f U := by
  obtain ⟨base,a,b,c,i,j,eq⟩ := h
  obtain ⟨U,hu⟩ := (M.bar_iff base).mp part a
  exact ⟨_,(Move.signed b c i j).respects hu eq⟩

theorem Decodes.sound {N : ℕ} [NeZero N] {l : List Shape}
    (big : 6 ≤ N) (div : 3 ∣ N) (h : Decodes M E (N,l))
    (part : Partition M.d (M.π ⁻¹' E)) : Circuit.Problem (N,l) := by
  let _ : Fact (Parameters.prime N 2).Prime := Circuit.primeFact _ _
  let _ : Fact (Parameters.prime N 9).Prime := Circuit.primeFact _ _
  refine ⟨big,div,(Circuit.characterize (sizes N 0 7 (NeZero.pos _))).mpr ?_⟩
  exact ⟨fun t => (h.2 t).respects M E part,h.1.respects M E part⟩

end QuarterTurns.Mask

namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Grid Book Copies Mask
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
    {G I J K : Type} [AddCommGroup G] (M : Layer G I J K) (E : Set G)

theorem expose (b : Cell → Book.Wire N l → Prop) (h : Signals N l b)
    (a : W N l → Data N l) (loc : Book.Vertex N l → A N l)
    (visible : ∀ v z j, (net N l).incident v j →
      (bit N l (a (pos N l (loc v) z)) j ↔ b z j))
    (trace : Follows M E (pos N l) a) : Decodes M E (N,l) := by
  obtain ⟨base,trace⟩ := trace
  have read (v : Book.Vertex N l) :
      ∃ i, ∀ z t, M.record base i z = M.record base i t →
        ∀ j, (net N l).incident v j → (b z j ↔ b t j) := by
    obtain ⟨i,hi⟩ := trace (loc v)
    refine ⟨i,fun z t eq j inc => (visible v z j inc).symm.trans ?_⟩
    rw [hi z t eq,visible v t j inc]
  obtain ⟨_,prod,⟨X,P',hx,_,col⟩,⟨Y,Q',hy,_,row⟩⟩ := h
  have sz := Grid.sizes N 0 7 (NeZero.pos _)
  obtain ⟨u,i,hi⟩ := (check_axis X P' hx).recover sz.hp sz.cp (not_three sz.hq)
  obtain ⟨v,j,hj⟩ := (check_axis Y Q' hy).recover sz.hq sz.cq (not_three sz.hp)
  let m := Move.signed u v i j
  have pair_eq (x : Cell) (t : Rows l) :
      (b (m.cell x) (.col t),b (m.cell x) (.row t)) = BarVertex.pair N t.val x := by
    rw [propext (col _ _),propext (row _ _)]
    change (column _ (X (Move.line u i x.1)),Grid.row _ (Y (Move.line v j x.2))) = _
    rw [hi,hj]
    rfl
  constructor
  · obtain ⟨k,hk⟩ := read .common
    refine ⟨base,k,u,v,i,j,fun x y eq => ?_⟩
    rw [← identity_label]
    funext t
    have same := hk _ _ eq (.product t) (.inr rfl)
    rw [prod,prod] at same
    have p := pair_eq x t
    have q := pair_eq y t
    change b (m.cell x) (.col t) ∧ b (m.cell x) (.row t) ↔
      b (m.cell y) (.col t) ∧ b (m.cell y) (.row t) at same
    rw [(Prod.mk.inj p).1,(Prod.mk.inj p).2,(Prod.mk.inj q).1,(Prod.mk.inj q).2] at same
    exact propext same
  · intro t
    obtain ⟨k,hk⟩ := read (.bar t)
    refine ⟨base,k,u,v,i,j,fun x y eq => ?_⟩
    exact (pair_eq x t).symm.trans ((Prod.ext
      (propext (hk _ _ eq (.col t) (.inr rfl)))
      (propext (hk _ _ eq (.row t) (.inr rfl)))).trans (pair_eq y t))

end
end QuarterTurns.Circuit.Layout.VertexTests
