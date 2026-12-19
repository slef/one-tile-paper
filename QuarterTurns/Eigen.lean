import QuarterTurns.Factors
import Mathlib.NumberTheory.Wilson

/-! Eigenbasis for the auxiliary squares, including the lift through
the square-zero ideal of high digits in ZMod (p*p). -/
namespace QuarterTurns.Eigen
open Layers Position
variable {L : ℕ}

structure Data (L : ℕ) where
  i : ZMod L
  root : i^2 = -1
  half : ZMod L
  two : 2*half = 1

def prime (p : ℕ) [Fact p.Prime] (h : p % 4 = 1) : Data p where
  i := ↑(Nat.factorial ((p-1)/2))
  root := ZMod.half_factorial_sq_eq_neg_one (by omega)
  half := ↑(ZMod.unitOfCoprime 2 (show Nat.Coprime 2 p by
    rw [Nat.coprime_two_left,Nat.odd_iff]; omega))⁻¹
  two := by
    have hc : Nat.Coprime 2 p := by rw [Nat.coprime_two_left,Nat.odd_iff]; omega
    simpa [ZMod.coe_unitOfCoprime] using Units.mul_inv (ZMod.unitOfCoprime 2 hc)

theorem high_of_low [NeZero L] {x : Coord L} (h : low L x = 0) : ∃ t, x = high t := by
  obtain ⟨⟨a,b⟩,e⟩ := Window.digits.2 x
  change high a + lift b = x at e
  subst x
  simp at h
  subst b
  exact ⟨a,by simp [lift]⟩

theorem product_zero [NeZero L] {x y : Coord L} (h : low L x = 0) (k : low L y = 0) :
    x*y = 0 := by
  obtain ⟨a,rfl⟩ := high_of_low h
  obtain ⟨b,rfl⟩ := high_of_low k
  simp only [high,Nat.cast_mul]
  rw [mul_mul_mul_comm,← Nat.cast_mul,ZMod.natCast_self,zero_mul]

theorem nilpotent [NeZero L] {x : Coord L} (h : low L x = 0) : x^2 = 0 := by
  rw [pow_two,product_zero h h]

namespace Data
variable (D : Data L)

def raisedRoot := lift D.i + lift D.i * (lift D.i ^ 2 + 1) * lift D.half

variable [NeZero L]

theorem raised_spec : D.raisedRoot ^ 2 = -1 := by
  let a := lift D.i
  let b := lift D.half
  let e := a^2+1
  have he : low L e = 0 := by simp [e,a,D.root]
  have hb : low L (2*b-1) = 0 := by simp [b,map_ofNat,D.two]
  have hz : e^2 = 0 := nilpotent he
  have cross := product_zero he hb
  change (a + a * e * b)^2 = -1
  calc
    _ = -1 + e^2*(2*b+a^2*b^2) - e*(2*b-1) := by unfold e; ring
    _ = _ := by rw [hz,cross,zero_mul,add_zero,sub_zero]

def raised : Data (L*L) where
  i := D.raisedRoot
  root := D.raised_spec
  half := lift D.half * (2-2*lift D.half)
  two := by
    have h : low L (2*lift D.half-1) = 0 := by simp [map_ofNat,D.two]
    calc
      _ = 1 - (2*lift D.half-1)^2 := by ring
      _ = 1 := by rw [nilpotent h,sub_zero]

omit [NeZero L] in
theorem inverse (x : ZMod L) : D.i * (D.i*x) = -x := by
  rw [← mul_assoc,← pow_two,D.root,neg_one_mul]

def basis : Sq L ≃+ Sq L where
  toFun := fun x => (x.1 + D.i*x.2,x.1 - D.i*x.2)
  invFun := fun y => (D.half*(y.1+y.2),D.half*(D.i*(y.2-y.1)))
  left_inv := by
    rintro ⟨a,b⟩
    ext <;> dsimp
    · calc
        _ = 2*D.half*a := by ring
        _ = a := by rw [D.two,one_mul]
    · calc
        _ = -(2*D.half)*D.i^2*b := by ring
        _ = b := by rw [D.two,D.root]; ring
  right_inv := by
    rintro ⟨a,b⟩
    ext <;> dsimp
    · calc
        _ = D.half*(a+b+D.i^2*(b-a)) := by ring
        _ = 2*D.half*a := by rw [D.root]; ring
        _ = a := by rw [D.two,one_mul]
    · calc
        _ = D.half*(a+b-D.i^2*(b-a)) := by ring
        _ = 2*D.half*b := by rw [D.root]; ring
        _ = b := by rw [D.two,one_mul]
  map_add' := by intro x y; ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

omit [NeZero L] in
theorem diagonal (x : Cell) :
    D.basis (reduce L (J x)) =
      (D.i*(D.basis (reduce L x)).1, -D.i*(D.basis (reduce L x)).2) := by
  simp [basis,reduce_eq,J,mul_add,mul_sub,inverse,add_comm]
  ring

def single := (auxiliary L).rebase D.basis (fun _ _ => D.basis.injective.eq_iff)
def double := (paired L).rebase D.raised.basis (fun _ _ => D.raised.basis.injective.eq_iff)

end Data
end QuarterTurns.Eigen
