import QuarterTurns.Ordinary
import QuarterTurns.RotatedClock

/-! All four rotated ordinary activity tests on a fixed graph.
The offset on the product of private inputs runs over the whole
group after each turn. The private output offset stays zero. -/
namespace QuarterTurns.Channel
open Lift

variable {G P : Type} [AddCommGroup G] [AddCommGroup P] (f : G → P)

def direct : Set (G × P) := {u | u.2 = f u.1}

theorem direct_exact : Exact (direct f) (offsets (fun _ : Unit => 0) 0) := by
  rintro ⟨z,p⟩
  refine ⟨((),p-f z),by simp [direct,offsets],?_⟩
  rintro ⟨_,q⟩ h
  simp [direct,offsets] at h
  exact Prod.ext rfl (by rw [← h,sub_sub_cancel])

theorem direct_read (z : G) : output (direct_exact f) z = f z := by
  have h := (basic (direct_exact f) z () (f z)).mp (by simp [direct])
  exact h.2.symm

end QuarterTurns.Channel

namespace QuarterTurns.Ordinary
open Function Blocks Channel Lift Orbit RotatedClock

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
abbrev Space (A B D : Type) := ((A × B) × D) × (A × B) × D

def move (C : Blocks.Clock A B) (u : D ≃+ D) (d : A × B) (k : D) :=
  (C.ρ d,u k)

def lineOffsets (C : Blocks.Clock A B) (D : Type) [AddCommGroup D] :=
  test (fun _ : Unit => 0) C (move C (AddEquiv.refl D))

variable {J : Type} [DecidableEq J] {I H K : J → Type} [∀ i, AddCommGroup (K i)]
    (P : ∀ j, K j ≃ Slot (I j) (H j) A B) (j : J)

def graph := direct (fun p : (A × B) × (∀ i, K i) => view P j p.1 p.2)

theorem equation [Fintype A] [Fintype B] [Finite (∀ i, K i)]
    (C : Blocks.Clock A B) (u : (∀ i, K i) ≃+ (∀ i, K i)) :
    Exact (graph P j) (test (fun _ : Unit => 0) C (move C u)) := by
  apply Ordinary.exact P (direct_exact _) C _ (fun _ => j) Prod.fst
    (fun z => u.toEquiv.trans (Equiv.subLeft z.2))
  intro z d k
  rw [direct_read]
  rfl

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (a : Clock.Multiplier (ZMod p)) (b : Clock.Multiplier (ZMod q))
    (X : Eigen.Data p) (Y : Eigen.Data q)

noncomputable def turn (u : D ≃+ D) (z : Space (ZMod p) (ZMod q) D) :
    Space (ZMod p) (ZMod q) D :=
  let x := X.single.turn (z.1.1.1,z.2.1.1)
  let y := Y.single.turn (z.1.1.2,z.2.1.2)
  (((x.1,y.1),u z.1.2),(x.2,y.2),-u z.2.2)

def power (u : D ≃+ D) (k : Fin 4) :=
  spin (fun e => e.trans u) k (AddEquiv.refl D)

theorem rotation (u : D ≃+ D) (k : Fin 4) (x : Unit × (ZMod p × ZMod q) × D) :
    spin (turn X Y u) k (lineOffsets (Clock.offsets a b false) D x) =
    test (fun _ : Unit => 0) (clock a b X Y k) (move (clock a b X Y k) (power u k)) x := by
  let pack := fun (t : (ZMod p × ZMod p) × (ZMod q × ZMod q)) (l : D) =>
    (((t.1.1,t.2.1),l),(t.1.2,t.2.2),(0 : D))
  have eq : spin (turn X Y u) k (lineOffsets (Clock.offsets a b false) D x) =
      pack (Prod.map (spin X.single.turn k) (spin Y.single.turn k) (squareOffsets a b x.2.1))
        (power u k x.2.2) := by
    fin_cases k <;> simp [spin,power,turn,pack,lineOffsets,test,batch,move,Clock.offsets,
      Position.signed,squareOffsets]
  rw [eq,rotated]
  simp [pack,test,batch,move]

theorem turns [Finite (∀ i, K i)] (u : (∀ i, K i) ≃+ (∀ i, K i))
    (R : ∀ i, K i ≃ Slot (I i) (H i) (ZMod p) (ZMod q)) (k : Fin 4) :
    Exact (graph R j) (fun x =>
      spin (turn X Y u) k (lineOffsets (Clock.offsets a b false) (∀ i, K i) x)) := by
  simp_rw [rotation]
  exact equation R j _ _

end QuarterTurns.Ordinary
