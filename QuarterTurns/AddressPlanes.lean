import QuarterTurns.AddressCompiler

/-! Reading a prescribed address on a whole bar plane. The inverse
coordinate choice is independent of the cell and of the other axes. -/
namespace QuarterTurns.Circuit.Layout.Book
open Function Parameters Layers Channel Lift Bundle Copies Address
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) {E : Type} (L : E → Type)

abbrev Letters (i : Axis N l) := Letter N l (some i)
abbrev Addr := ∀ i, Letters N l i

def address (u : Labels N l L) : Addr N l := T N l L u

def positions (b : Addr N l) : Low N l
  | .inl _ => 0
  | .inr none => 0
  | .inr (some i) => (b i,0)

def atDigits (b : Addr N l) : A N l := ((0,positions N l b),0)

theorem at_x (b : Addr N l) (i : Axis N l) (z : Cell) :
    x N l (some i) (pos N l (atDigits N l b) z) = b i :=
  congrArg Prod.fst (read_pos N l (some i) (atDigits N l b) z)

variable {a : W N l → Labels N l L} (aff : Affine N l L a)

include aff in
theorem planes (b : Addr N l) :
    ∃ r : A N l, ∀ z, address N l L (a (pos N l r z)) = b := by
  choose c t u ne eq using aff
  let d : Addr N l := fun i => (b i-t i) / c i
  refine ⟨atDigits N l d,fun z => funext fun i => ?_⟩
  change T N l L _ i = b i
  rw [(eq i _).1,at_x]
  exact (congrArg (· + t i) (mul_div_cancel₀ (b i - t i) (ne i))).trans (sub_add_cancel _ _)

include aff in
theorem address_iff (w w' : W N l) :
    address N l L (a w) = address N l L (a w') ↔
      ∀ i : Axis N l, x N l (some i) w = x N l (some i) w' := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  obtain ⟨c,t,u,hc,h⟩ := aff i
  change T N l L _ i = T N l L _ i ↔ _
  rw [(h w).1,(h w').1,add_left_inj,mul_right_inj' hc]

include aff in
theorem same_line (w : W N l) (i : Axis N l) (v : Letters N l i) :
    Same i (address N l L (a (w - step N l (some i) false v))) (address N l L (a w)) := by
  intro j hj
  obtain ⟨c,t,u,_,h⟩ := aff j
  change T N l L _ j = T N l L _ j
  have ne : some j ≠ some i := fun e => hj (Option.some.inj e)
  rw [(h _).1,(h w).1,map_sub]
  simp [step,x,apart N l (some j) (some i) ne]

abbrev Base := Core.Points N (P N) (Q N)
def keep : W N l →+ Base N × Addr N l where
  toFun w := (w.1.1,fun i => x N l (some i) w)
  map_zero' := by simp [funext_iff]
  map_add' _ _ := by simp [Prod.ext_iff,funext_iff]

include aff in
theorem keep_eq {w w' : W N l} (core : w.1.1 = w'.1.1)
    (addr : address N l L (a w) = address N l L (a w')) :
    keep N l w = keep N l w' :=
  Prod.ext core (funext ((address_iff N l L aff _ _).mp addr))

variable [NeZero N]
theorem keep_closed (w : W N l) (h : keep N l w = 0) : keep N l (spin N l w) = 0 := by
  obtain ⟨he,hx⟩ := Prod.mk.inj h
  refine Prod.ext ?_ (funext (fun i => x_closed N l (some i) w (congrFun hx i)))
  change ((inputs N l).turn w.1).1 = 0
  rw [inputs,Layer.join_turn]
  change (core N).turn w.1.1 = 0
  change w.1.1 = 0 at he
  rw [he,Layer.turn_zero]

end
end QuarterTurns.Circuit.Layout.Book
