import QuarterTurns.ForwardPlot

/-! The two dropped digits leave exactly the position offset and
the free private high digit in the single-seed equation. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
open PositionSeed
variable (s j : Bool)

abbrev DirParam := Tone N l s j × Digit (Period N s) × Digit (Width N l s j)
abbrev posOffset := (Pos.seed N l s j).batch (Pos.line N l s) (Pos.dummy N l s)
abbrev point (u : B N l) (a : DirParam N l s j) := win N l u + (posOffset N l s j a).1
abbrev dropped (u : B N l) := (Pos.slot N l s (Pos.priv s j)).read u = 0

def digit : ∀ s, B N l → Digit (Period N s)
  | false,u => u.1.2.1.1
  | true,u => u.1.2.2.1

def freeDigit (u : B N l) (a : DirParam N l s j) : Coord (Width N l s j) :=
  high (u.2 (.inl (Pos.priv s j))).2 + lift a.2.2

abbrev params (u : B N l) (a : DirParam N l s j) :=
  (a.1,a.2.1,digit N l s u,freeDigit N l s j u a)

omit [NeZero N] in
theorem recover {u v : B N l} {a b : DirParam N l s j}
    (h : params N l s j u a = params N l s j v b) : a = b := by
  obtain ⟨f,g,_,k⟩ := (show a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ digit N l s u = digit N l s v ∧
      freeDigit N l s j u a = freeDigit N l s j v b by simpa only [params,Prod.mk.injEq] using h)
  have e := congrArg (low _) k
  simp [freeDigit] at e
  exact Prod.ext f (Prod.ext g e)

variable (r : Fin 4) (u : B N l) (a : DirParam N l s j)

theorem projection (z : W N l) :
    square N l s (S N l r z) = Orbit.spin rot r (square N l s z) := by
  cases s <;> simp only [square,core_power]

theorem square_offset (hu : dropped N l s j u) :
    square N l s (S N l r (point N l s j u a)) =
      shift r a.2.1 (digit N l s u) := by
  rw [projection,PositionSeed.shift]
  apply congrArg (Orbit.spin rot r)
  have h : Pos.see N s u.1 = 0 := congrArg Prod.fst hu
  cases s <;> simp [Pos.see] at h <;>
    simp [square,point,win,Core.window,posOffset,PositionActivity.Seed.batch,Pos.seed,
      Pos.key,place,Pos.line,Pos.dummy,expand,Core.firstDummy,Core.secondDummy,inject,
      digit,Prod.ext_iff,Prod.map,h] <;> simp [lift,add_comm]

theorem private_power (z : W N l) :
    (S N l r z).1.2 (.inl (Pos.priv s j)) =
      Orbit.spin rot r (z.1.2 (.inl (Pos.priv s j))) := by
  rw [block_power]
  have e : (piece N l (.inl (Pos.priv s j))).turn = rot := by
    funext w
    apply turn_formula _ rot _ w
    intro x
    change reduce _ (J x) = rot (reduce _ x)
    simp [J,rot,reduce_eq]
  rw [e]

theorem private_offset (hu : dropped N l s j u) :
    (S N l r (point N l s j u a)).1.2 (.inl (Pos.priv s j)) =
      free r (freeDigit N l s j u a) := by
  rw [private_power,free]
  congr 1
  have h : (u.2 (.inl (Pos.priv s j))).1 = 0 := congrArg Prod.snd hu
  cases s <;> simp [point,win,posOffset,PositionActivity.Seed.batch,Pos.seed,Pos.line,
      Pos.dummy,Pos.key,place,expand,inject,h,high_zero,freeDigit]

theorem pins :
    (point N l s j u a).2 =
    pin N l (Pos.left N l s j) (Clock.rho (Pos.seed N l s j).left (Pos.seed N l s j).right a.1).1 +
    pin N l (Pos.right N l s j) (Clock.rho (Pos.seed N l s j).left (Pos.seed N l s j).right a.1).2 := by
  cases s <;> simp [point,win,posOffset,PositionActivity.Seed.batch,Pos.seed,Pos.line,
      Pos.dummy,Pos.key,place,expand,inject]

theorem notes : pair N l (Pos.left N l s j) (Pos.right N l s j) (point N l s j u a).2 =
    Clock.rho (Pos.seed N l s j).left (Pos.seed N l s j).right a.1 := by
  have ne : Pos.left N l s j ≠ Pos.right N l s j := by cases s <;> cases j <;> simp [Pos.left,Pos.right]
  rw [pins]
  simp [pair,pin,Pi.single_eq_of_ne ne,Pi.single_eq_of_ne ne.symm]

theorem other_clock : (point N l s j u a).2 (Pos.left N l s (!j)) = 0 := by
  have ne : Pos.left N l s (!j) ≠ Pos.right N l s j := by
    cases s <;> cases j <;> simp [Pos.left,Pos.right]
  have nf : Pos.left N l s (!j) ≠ Pos.left N l s j := by cases s <;> cases j <;> simp [Pos.left]
  rw [pins]
  simp [pin,Pi.single_eq_of_ne ne,Pi.single_eq_of_ne nf]

end
end QuarterTurns.Circuit.Layout.Forward
