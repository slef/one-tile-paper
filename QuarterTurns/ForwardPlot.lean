import QuarterTurns.ForwardChecks

/-! Project a physical placement onto one position seed. Its graph
depends only on the line recipe and the other seed's first clock. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
open PositionSeed
variable (s j : Bool)

abbrev Width := Pos.alphabet N l s j
abbrev Period := Pos.period N s
abbrev Field := Space (Period N s) (Width N l s j)
  (Value N l (Pos.left N l s j)) (Value N l (Pos.right N l s j))
abbrev Other := Value N l (Pos.left N l s (!j))

def square : ∀ s, W N l → Sq (Period N s * Period N s)
  | false,x => x.1.1.2.1
  | true,x => x.1.1.2.2

def physical (x : W N l) (d : D N l) : Field N l s j :=
  (tone N l s j (pull N l x),square N l s x,
    pair N l (Pos.left N l s j) (Pos.right N l s j) d,x.1.2 (.inl (Pos.priv s j)))

def plot (E : Pattern N l s) : ∀ j, Other N l s j → Set (Field N l s j)
  | false,a => Set.range (PositionSeed.data (E.L a) E.src E.dst (Pos.pair N l s).P)
  | true,a => Set.range (PositionSeed.data (E.R a) E.src E.dst (Pos.pair N l s).Q)

omit [NeZero N] in
theorem actual_square {x : W N l} {d : D N l} (hx : (x,d) ∈ graph N l) :
    let u := pull N l x
    let a := square N l s x
    a = (high (indexAtSide N l s u),high (top a.2) + lift (delta N l s u)) := by
  let a := square N l s x
  have zero : low _ a.1 = 0 := by
    cases s
    · exact (active_zero N l hx).1
    · exact (active_zero N l hx).2
  have md : low _ a.2 = delta N l s (pull N l x) := by
    cases s
    · exact sub_eq_zero.mp (congrArg (fun b => b.1.2.1.2) hx.1)
    · exact sub_eq_zero.mp (congrArg (fun b => b.1.2.2.2) hx.1)
  have f : top a.1 = indexAtSide N l s (pull N l x) := by cases s <;> rfl
  change a = _
  rw [← f,← md]
  exact Prod.ext (by simpa [zero,lift] using (parts a.1).symm) (parts a.2).symm

omit [NeZero N] in
theorem actual_private {x : W N l} {d : D N l} (hx : (x,d) ∈ graph N l) :
    let u := pull N l x
    let k := key N l s j u
    let z := privateOut N l s j u
    x.1.2 (.inl (Pos.priv s j)) = (high z.2 + lift k.1,high z.1 + lift k.2) := by
  have eq := (congrFun (stored N l hx) (.inl (Pos.priv s j))).trans
    (high_key N l (pull N l x) s j)
  dsimp only
  rw [← eq]
  exact Prod.ext (parts _).symm (parts _).symm

theorem on_plot {x : W N l} {d : D N l} (hx : (x,d) ∈ graph N l) :
    physical N l s j x d ∈ plot N l s (chosen N l s (pull N l x)) j
      (x.2 (Pos.left N l s (!j))) := by
  let u := pull N l x
  let E := chosen N l s u
  let v := indexAtSide N l s u
  let a := tone N l s false u
  let c := tone N l s true u
  have co : pair N l (Pos.left N l s j) (Pos.right N l s j) d = observed N l s j u := by
    rw [show d = _ from hx.2]
    exact displays N l s j u
  have sq := actual_square N l s hx
  have pr := actual_private N l s j hx
  unfold physical
  rw [co,sq,pr]
  cases j
  · let k := key N l s false u
    refine ⟨(a,v,top (square N l s x).2,k.1,k.2),?_⟩
    change PositionSeed.data (E.L c.1) E.src E.dst (Pos.pair N l s).P _ = _
    simp only [PositionSeed.data,useful,privateSquare,Seed.Layout.colour,Seed.Layout.privateOut,
      E.independentL]
    rfl
  · let k := key N l s true u
    refine ⟨(c,v,top (square N l s x).2,k.1,k.2),?_⟩
    change PositionSeed.data (E.R a.1) E.src E.dst (Pos.pair N l s).Q _ = _
    simp only [PositionSeed.data,useful,privateSquare,Seed.Layout.colour,Seed.Layout.privateOut,
      E.independentR,← E.agree]
    rfl

end
end QuarterTurns.Circuit.Layout.Forward
