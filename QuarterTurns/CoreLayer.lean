import QuarterTurns.ProductLayer
import QuarterTurns.Dummy
import QuarterTurns.Grid

/-! The period square and two perpendicular position squares, with
their actual CRT map, target, windows and both dummy directions. -/
namespace QuarterTurns.Core
open Layers Position Function
variable {N p q : ℕ} [NeZero p] [NeZero q]

abbrev Points (N p q : ℕ) := Sq N × Sq (p*p) × Sq (q*q)
abbrev Windows (p q : ℕ) := Unit × Sq p × Sq q

structure Sizes (N p q : ℕ) : Prop where
  cp : N.Coprime p
  cq : N.Coprime q
  pq : p.Coprime q

theorem standard (N : ℕ) (h : 0 < N) : Sizes N (Parameters.prime N 2) (Parameters.prime N 9) :=
  ⟨(Parameters.avoids h _).symm,(Parameters.avoids h _).symm,
    Parameters.coprime _ (by decide)⟩

variable (h : Sizes N p q)

def axis (p : ℕ) [NeZero p] (b : Bool) :=
  positionAt (L := p) b (Nat.coprime_one_left _) 0

def positions (pq : p.Coprime q) :=
  (axis p false).join (axis q true)
    ((pq.mul_right pq).mul_left (pq.mul_right pq))

def layer (h : Sizes N p q) :=
  (ordinary (0 : Sq N)).join (positions h.pq)
    ((h.cp.mul_right h.cp).mul_right (h.cq.mul_right h.cq))

def window (N : ℕ) (b : Windows p q) : Points N p q :=
  (0,Prod.map lift lift b.2.1,Prod.map lift lift b.2.2)

def plane (N p q : ℕ) (z : Cell) : Points N p q :=
  (reduce N z, (high (z.1 : ZMod p), high (z.2 : ZMod p)),
    (high (z.2 : ZMod q), -high (z.1 : ZMod q)))

theorem offsets : (layer h).offset = window N := rfl
theorem modulus : (layer h).m = N * ((p*p)*(q*q)) := rfl
theorem spacing : (layer h).d = p*q := Nat.one_mul _

theorem axis_step (p : ℕ) [NeZero p] (b : Bool) (z : Cell) :
    (axis p b).π (((axis p b).d : ℤ) • z) = axes b _ (Prod.map high high (reduce p z)) := by
  change (positionAt (L := p) b (Nat.coprime_one_left _) 0).π ((p : ℤ) • z) = _
  simpa only [one_mul] using position_step b (L := p) (Nat.coprime_one_left _) 0 z

theorem step (z : Cell) : (layer h).π (((layer h).d : ℤ) • z) = plane N p q z := by
  unfold layer
  erw [Layer.join_step]
  unfold positions
  erw [Layer.join_step,axis_step,axis_step]
  change (reduce N ((↑(1 : ℕ) : ℤ) • z),_) = _
  rw [Nat.cast_one,one_smul]
  rfl

theorem location (a : Unit × Unit × Unit) (z : Cell) :
    (layer h).target a + (layer h).π (((layer h).d : ℤ) • z) = plane N p q z := by
  rw [step,show (layer h).target a = 0 by rfl,zero_add]

theorem turn (x : Points N p q) :
    (layer h).turn x = (rot x.1,rot x.2.1,rot x.2.2) := by
  unfold layer
  erw [Layer.join_turn]
  unfold positions
  erw [Layer.join_turn]
  refine Prod.ext (turn_formula _ rot ?_ _) (Prod.ext ?_ ?_)
  · intro y
    simp [ordinary,reduce_eq,J,rot]
  · exact position_turn _ _ _ _
  · exact position_turn _ _ _ _

theorem stable : (layer h).Stable := by
  apply Layer.join_stable
  · refine ⟨0,fun _ => ⟨(),?_⟩⟩
    change (ordinary (0 : Sq N)).turn 0 = 0 + 0
    rw [Layer.turn_zero,zero_add]
  · exact Layer.join_stable _ _ _ (position_stable _ _ _) (position_stable _ _ _)

def firstDummy (N p q : ℕ) : Coord p →+ Points N p q where
  toFun t := (0,(0,t),0)
  map_zero' := rfl
  map_add' _ _ := by simp

def secondDummy (N p q : ℕ) : Coord q →+ Points N p q where
  toFun t := (0,0,(0,t))
  map_zero' := rfl
  map_add' _ _ := by simp

omit [NeZero q] in
theorem first_slide : Guard.Sliding (firstDummy N p q) (window N) := by
  apply Guard.sliding
  rintro ⟨b,⟨i,j⟩,k⟩
  refine ⟨(0,(lift i,0),Prod.map lift lift k),j,?_,fun l => ⟨(b,(i,l),k),?_⟩⟩ <;>
    simp [window,firstDummy]

omit [NeZero p] in
theorem second_slide : Guard.Sliding (secondDummy N p q) (window N) := by
  apply Guard.sliding
  rintro ⟨b,k,i,j⟩
  refine ⟨(0,Prod.map lift lift k,(lift i,0)),j,?_,fun l => ⟨(b,k,i,l),?_⟩⟩ <;>
    simp [window,secondDummy]

end QuarterTurns.Core
