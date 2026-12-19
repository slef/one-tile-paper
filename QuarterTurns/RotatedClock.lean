import QuarterTurns.Stable
import QuarterTurns.Seed
import Mathlib.Algebra.Field.ZMod

/-! The offsets used by the local inversions are the actual rotations
of the clock/output pairs in their auxiliary eigenbasis squares. -/
namespace QuarterTurns.RotatedClock
open Function Orbit Position Layers

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def transport (C : Blocks.Clock A B) (f : A ≃+ A) (g : B ≃+ B) : Blocks.Clock A B where
  e := fun d => (f (C.e d).1,g (C.e d).2)
  ρ := fun d => (f (C.ρ d).1,g (C.ρ d).2)
  row := by
    intro x y he
    apply C.row
    obtain ⟨a,b⟩ := Prod.mk.inj he
    exact Prod.ext (f.injective (by rw [map_add,map_add]; exact a)) (g.injective b)
  col := by
    intro x y he
    apply C.col
    obtain ⟨a,b⟩ := Prod.mk.inj he
    exact Prod.ext (f.injective a) (g.injective (by rw [map_add,map_add]; exact b))

variable {r : ℕ} (D : Eigen.Data r)

def unit : ZMod r ≃+ ZMod r where
  toFun := fun x => -D.i*x
  invFun := fun x => D.i*x
  left_inv := by intro x; simp [D.inverse]
  right_inv := by intro x; simp [D.inverse]
  map_add' := fun _ _ => mul_add _ _ _

def factor (k : Fin 4) : ZMod r ≃+ ZMod r :=
  spin (fun e => e.trans (unit D)) k (AddEquiv.refl _)

def odd (k : Fin 4) := decide (k = 1 ∨ k = 3)

theorem one_turn [NeZero r] (x : Sq r) :
    D.single.turn x = (D.i*x.1,-D.i*x.2) :=
  turn_formula _ (fun z => (D.i*z.1,-D.i*z.2)) D.diagonal x

theorem action [NeZero r] (k : Fin 4) (x y : ZMod r) :
    spin D.single.turn k (x,y) = (factor D k (signed (odd k) x),factor D k y) := by
  fin_cases k <;> simp [spin,factor,unit,odd,signed,one_turn]

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (a : Clock.Multiplier (ZMod p)) (b : Clock.Multiplier (ZMod q))
    (P : Eigen.Data p) (Q : Eigen.Data q)

def clock (k : Fin 4) : Blocks.Clock (ZMod p) (ZMod q) :=
  transport (Clock.offsets a b (odd k)) (factor P k) (factor Q k)

def squareOffsets (d : ZMod p × ZMod q) : Sq p × Sq q :=
  (((Clock.rho a b d).1,(Clock.e a d).1),((Clock.rho a b d).2,(Clock.e a d).2))

theorem rotated (k : Fin 4) (d : ZMod p × ZMod q) :
    Prod.map (spin P.single.turn k) (spin Q.single.turn k) (squareOffsets a b d) =
      let c := clock a b P Q k
      (((c.ρ d).1,(c.e d).1),((c.ρ d).2,(c.e d).2)) := by
  simp only [squareOffsets,Prod.map_apply,action]
  cases h : odd k <;> simp [clock,transport,Clock.offsets,h,signed]

theorem distinct (C : Blocks.Clock A B) :
    Injective (fun d => (C.e d,C.ρ d)) := by
  intro x y he
  obtain ⟨e,f⟩ := Prod.mk.inj he
  apply C.row
  simp [e,f]

end QuarterTurns.RotatedClock
