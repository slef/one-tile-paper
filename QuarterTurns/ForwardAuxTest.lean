import QuarterTurns.ForwardClock

/-! A sufficient condition for all rotations of an auxiliary batch.
The chosen table may vary with all untouched direct ports and with
the transverse address. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

variable (i : Names N l) (rev : Bool) (p q k : Ports N l)

structure Auxiliary where
  table : Input N l → Address.Table (Letter N l i) (Value N l p) (Value N l q) (Value N l k)
  pos : Input N l → Letter N l i
  valid : ∀ u, (table u).Valid
  equal : ∀ {u v j t}, Along N l i rev u v j t →
    (∀ a, a ≠ p → a ≠ q → a ≠ k → u.2.2 a = v.2.2 a) → table u = table v
  unique : ∀ {u v j t}, Along N l i rev u v j t → pos u = pos v → j = t
  values : ∀ u, (level N l i rev u, pair N l p q (assemble N l u).colour,
    (assemble N l u).colour k) = (table u).view (pos u) (pair N l p q u.2.2) (u.2.2 k)

variable (pq : p ≠ q) (pk : p ≠ k) (qk : q ≠ k)
    (m : Clock.Multiplier (Value N l p)) (n : Clock.Multiplier (Value N l q))

abbrev auxShift := (seed N l p q k pq pk qk m n).batch (step N l i rev)
abbrev auxPoint (u : B N l) (a : Notes N l p q) (j : Letter N l i) (t : Value N l k) :=
  win N l u + (auxShift N l i rev p q k pq pk qk m n (a,j,t)).1

theorem aux_coords (u : B N l) (a : Notes N l p q) (j : Letter N l i) (t : Value N l k) :
    let z := auxPoint N l i rev p q k pq pk qk m n u a j t
    pair N l p q z.2 = Clock.rho m n a ∧ z.2 k = t ∧
    ∀ b, b ≠ p → b ≠ q → b ≠ k → z.2 b = 0 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  rotate_left 2
  ·
    intro b hp hq hk
    simp [auxPoint,win,auxShift,AuxActivity.Seed.batch,seed,step,inc,place,inject,pin,
      Pi.single_eq_of_ne hp,Pi.single_eq_of_ne hq,Pi.single_eq_of_ne hk]
  all_goals simp [pair,auxPoint,win,auxShift,AuxActivity.Seed.batch,seed,step,inc,place,inject,
    pin,Pi.single_eq_of_ne pq,Pi.single_eq_of_ne pq.symm,Pi.single_eq_of_ne pk,
    Pi.single_eq_of_ne qk,Pi.single_eq_of_ne pk.symm,Pi.single_eq_of_ne qk.symm]

theorem aux_test (A : Auxiliary N l i rev p q k) :
    good N l ((seed N l p q k pq pk qk m n).tests (slot N l i rev) (step N l i rev) none) := by
  let c := seed N l p q k pq pk qk m n
  apply (slot N l i rev).turns (c.colour.read.prod c.beta) (c.batch (step N l i rev))
    _ _ _ (by simp [Fintype.card_prod,Nat.mul_comm,Nat.mul_assoc])
    (basic N l _) ((quotient N l).input_stable (off N l) (rotation N l) (stable N l)).2
  rintro r ⟨a,j,t⟩ ⟨b,h,g⟩ u v x y d e hu hv hx hy eq out
  have E := aux_coords N l i rev p q k pq pk qk m n u a j t
  have H := aux_coords N l i rev p q k pq pk qk m n v b h g
  have same := along N l r i hx hy rev u v hu hv _ _ j h
    (by simp [c,AuxActivity.Seed.batch,seed,inject]) (by simp [c,AuxActivity.Seed.batch,seed,inject]) eq
  have fixed := A.equal same (fun z hp hq hk => port_in N l r z eq
    ((E.2.2 z hp hq hk).trans (H.2.2 z hp hq hk).symm))
  have clk := clock_in N l r p q m n (a := a) (b := b) eq E.1 H.1
  have co := clock_out N l r p q m n (a := a) (b := b) (d := d) (e := e) (congrArg Prod.fst out)
  have f : 0 + ((R N l r).symm d) k = 0 + ((R N l r).symm e) k := congrArg Prod.snd out
  have digit := port_out N l r k (add_left_cancel f)
  have L := A.values (pull N l x)
  have M := A.values (pull N l y)
  rw [← fixed] at M
  rw [show d = _ from hx.2,show e = _ from hy.2] at digit co
  have ht := same.hi
  obtain ⟨pos,ab,ke⟩ := table_invert _ (A.valid (pull N l x)) _ clk
    ((congrArg Prod.fst L).symm.trans (ht.trans (congrArg Prod.fst M)))
    (by erw [← L,← M]; exact co) (by erw [← L,← M]; exact digit)
  exact Prod.ext ab (Prod.ext (A.unique same pos)
    (E.2.1.symm.trans ((port_shift N l r k eq ke).trans H.2.1)))

end
end QuarterTurns.Circuit.Layout.Forward
