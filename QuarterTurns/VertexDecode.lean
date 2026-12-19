import QuarterTurns.VertexTests

/-! Reverse direction through the coordinate and rectangle vertices.
The remaining position requirements refer only to the Boolean wires
at the selector, interval and mixed-test endpoints. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Position Guard Grid Channel Lift Bundle Copies Book
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) (b : Cell → Book.Wire N l → Prop)

def Checked :=
  Check (Q N) (fun t x => b (x,0) (.horizontal t)) ∧
  Check (P N) (fun t y => b (0,y) (.vertical t))

def PeriodicSelectors {p : ℕ} (u : Answers N p) :=
  ∀ (h : ZMod p) (x y : ℤ), (x : ZMod p) = y → (u (.inl h) x ↔ u (.inl h) y)

variable [NeZero N]
structure Decoded : Prop where
  planes : (net N l).Planes b
  products : Products N l b
  horizontal : ∀ z t, b z (.horizontal t) ↔ b (z.1,0) (.horizontal t)
  vertical : ∀ z t, b z (.vertical t) ↔ b (0,z.2) (.vertical t)
  xSelectors : PeriodicSelectors N (fun t x => b (x,0) (.horizontal t))
  ySelectors : PeriodicSelectors N (fun t y => b (0,y) (.vertical t))
  signals : Checked N l b → Signals N l b

omit [NeZero N] in
theorem answer_ask {p : ℕ} [Fact p.Prime] (f : ZMod N → ZMod N) (g : ZMod p → ZMod p)
    (t : Ask N p) (x : ℤ) : answer N (f x) (g x) t ↔ ask f g t x := by
  rcases t with _|_|_ <;> rfl

theorem read_vertices
    (h : Delivery N l (Values N) (legal N l) (locks N l) b) : Decoded N l b := by
  obtain ⟨r,atV,eq,_,planes,a,d,loc,tests,live,dep,hr⟩ := h
  have prod : Products N l b := by
    intro z t
    obtain ⟨ok,atBar⟩ := atV (.bar t) z
    exact (eq (.bar t) z (.product t) (.inl rfl)).symm.trans
      ((ok.1.2.2 t atBar).trans (and_congr (eq (.bar t) z (.col t) (.inr rfl))
        (eq (.bar t) z (.row t) (.inr rfl))))
  have readOne (j : Key) (v : Book.Vertex N l) (g : Cell → SymbolAt N j)
      (hg : ∀ z z', g z = g z' → coord N j (Core.plane N (P N) (Q N) z) =
        coord N j (Core.plane N (P N) (Q N) z')) :
      ∃ f : SymbolAt N j → SymbolAt N j, ∀ z, value N l (r v z) j = f (g z) := by
    obtain ⟨f,hf⟩ := function_of N l (coord N j) dep live
      (a := fun w => value N l (a w) j) (tests j) (loc v) g hg
    exact ⟨f,fun z => by rw [hr]; exact hf z⟩
  obtain ⟨X,hX⟩ := readOne (false,false) .x (fun z => (z.1 : ZMod N)) (fun _ _ h => h)
  obtain ⟨Y,hY⟩ := readOne (true,false) .y (fun z => (z.2 : ZMod N)) (fun _ _ h => h)
  obtain ⟨p,hp⟩ := readOne (false,true) .x (fun z => (z.1 : ZMod (P N)))
    (fun _ _ h => congrArg high h)
  obtain ⟨q,hq⟩ := readOne (true,true) .y (fun z => (z.2 : ZMod (Q N)))
    (fun _ _ h => congrArg high h)
  have hor (z t) : b z (.horizontal t) ↔ ask (p := P N) (N := N) X p t z.1 := by
    obtain ⟨ok,atX⟩ := atV .x z
    refine (eq .x z (.horizontal t) (.inl rfl)).symm.trans (((ok.1.1 atX).1 t).trans ?_)
    rw [hX,hp]
    exact answer_ask N (p := P N) X p t z.1
  have ver (z t) : b z (.vertical t) ↔ ask (p := Q N) (N := N) Y q t z.2 := by
    obtain ⟨ok,atY⟩ := atV .y z
    refine (eq .y z (.vertical t) (.inl rfl)).symm.trans (((ok.1.2.1 atY).1 t).trans ?_)
    rw [hY,hq]
    exact answer_ask N (p := Q N) Y q t z.2
  refine ⟨planes,prod,fun z t => (hor z t).trans (hor (z.1,0) t).symm,
    fun z t => (ver z t).trans (ver (0,z.2) t).symm,?_,?_,?_⟩
  · intro h x y he
    refine (hor (x,0) (.inl h)).trans (Iff.trans ?_ (hor (y,0) (.inl h)).symm)
    change p (x : ZMod (P N)) = h ↔ p (y : ZMod (P N)) = h
    rw [he]
  · intro h x y he
    refine (ver (0,x) (.inl h)).trans (Iff.trans ?_ (ver (0,y) (.inl h)).symm)
    change q (x : ZMod (Q N)) = h ↔ q (y : ZMod (Q N)) = h
    rw [he]
  rintro ⟨ch,cv⟩
  have a1 : (fun t x => b (x,0) (.horizontal t)) = ask (p := P N) (N := N) X p :=
    funext fun t => funext fun x => propext (hor (x,0) t)
  have a2 : (fun t y => b (0,y) (.vertical t)) = ask (p := Q N) (N := N) Y q :=
    funext fun t => funext fun y => propext (ver (0,y) t)
  rw [a1] at ch
  rw [a2] at cv
  refine ⟨planes,prod,⟨X,p,ch,hor,?_⟩,⟨Y,q,cv,ver,?_⟩⟩
  · intro z t
    obtain ⟨ok,atX⟩ := atV .x z
    refine (eq .x z (.col t) (.inl rfl)).symm.trans (((ok.1.1 atX).2 t).trans ?_)
    rw [hX]
    rfl
  · intro z t
    obtain ⟨ok,atY⟩ := atV .y z
    refine (eq .y z (.row t) (.inl rfl)).symm.trans (((ok.1.2.1 atY).2 t).trans ?_)
    rw [hY]
    rfl

end
end QuarterTurns.Circuit.Layout.VertexTests
