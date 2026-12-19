import QuarterTurns.ForwardGeometry

/-! Extract clock equations from the physical equality and invert the
common auxiliary table. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

variable (r : Fin 4) (p q : Ports N l)
    (m : Clock.Multiplier (Value N l p)) (n : Clock.Multiplier (Value N l q))

abbrev Notes := Value N l p × Value N l q

theorem clock_in {x y z w : W N l} {a b : Notes N l p q}
    (eq : x + S N l r z = y + S N l r w)
    (hz : pair N l p q z.2 = Clock.rho m n a)
    (hw : pair N l p q w.2 = Clock.rho m n b) :
    pair N l p q x.2 + (C N l r p q m n).ρ a =
    pair N l p q y.2 + (C N l r p q m n).ρ b := by
  rw [← clock_power,← clock_power,← hz,← hw]
  have h (t : Ports N l) := congrArg (fun u => u.2 t) eq
  have g (t : Ports N l) := h t
  simp only [Prod.snd_add,Pi.add_apply,direct_power] at g
  exact Prod.ext (g p) (g q)

omit [NeZero N] in
theorem clock_out {d e : D N l} {a b : Notes N l p q}
    (eq : Clock.e m a + pair N l p q ((R N l r).symm d) =
      Clock.e m b + pair N l p q ((R N l r).symm e)) :
    (C N l r p q m n).e a + pair N l p q d =
    (C N l r p q m n).e b + pair N l p q e := by
  have h := congrArg (G N l r p q) eq
  rw [map_add,map_add,pair_power,pair_power] at h
  exact h

theorem port_in {x y z w : W N l} (eq : x + S N l r z = y + S N l r w)
    (same : z.2 p = w.2 p) : x.2 p = y.2 p := by
  have h := congrArg (fun u => u.2 p) eq
  simp only [Prod.snd_add,Pi.add_apply,direct_power,same,add_left_inj] at h
  exact h

theorem port_shift {x y z w : W N l} (eq : x + S N l r z = y + S N l r w)
    (same : x.2 p = y.2 p) : z.2 p = w.2 p := by
  have h := congrArg (fun u => u.2 p) eq
  simp only [Prod.snd_add,Pi.add_apply,direct_power,same,add_right_inj,
    AddEquiv.apply_eq_iff_eq] at h
  exact h

omit [NeZero N] in
theorem port_out {d e : D N l} (eq : ((R N l r).symm d) p = ((R N l r).symm e) p) :
    d p = e p := by
  have h := congrArg (F N l r p) eq
  rw [← colour_power,← colour_power,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply] at h
  exact h

section
variable {U A B K : Type} [AddCommGroup A] [AddCommGroup B]
theorem table_invert (T : Address.Table U A B K) (ok : T.Valid) (c : QuarterTurns.Blocks.Clock A B)
    {i j : U} {s t a b : A × B} {u v : K}
    (clock : s + c.ρ a = t + c.ρ b)
    (high : (T.view i s u).1 = (T.view j t v).1)
    (tag : c.e a + (T.view i s u).2.1 = c.e b + (T.view j t v).2.1)
    (key : (T.view i s u).2.2 = (T.view j t v).2.2) :
    i = j ∧ a = b ∧ u = v := by
  have h : (i,a,u) = (j,b,v) := by
    apply (ok c (s + c.ρ a)).1
    dsimp only
    rw [add_sub_cancel_right,clock,add_sub_cancel_right]
    exact Prod.ext high (Prod.ext tag key)
  simpa only [Prod.mk.injEq] using h
end

end
end QuarterTurns.Circuit.Layout.Forward
