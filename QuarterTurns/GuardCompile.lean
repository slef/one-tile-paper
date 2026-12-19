import QuarterTurns.Constraint
import QuarterTurns.GuardPair

/-! Add any finite list of ordinary frame guards and unguarded
invariances to the simultaneous compiler. -/
namespace QuarterTurns.Guard
open Function Channel Lift Bundle Copies
variable {V W D B K H : Type} {L : V → Type}
    [AddCommGroup W] [AddCommGroup D] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)]
    [Fintype B] [Nonempty B] [Fintype D]
    (F : ∀ i, Ordinary.Data (Alphabet L W i))
    {w : B → W} {s : W ≃+ W} (t : D ≃+ D)
    (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (r : Lines s K) (u : Lines s H) (i j : V)

def pairRequest (L : V → Type) (D : Type) : Request L W D :=
  fun a _ => Pair r u (fun x => a x i) (fun x => a x j)

noncomputable def pairConstraint [Finite K] [Finite H] (diff : i ≠ j) :
    Constraint F w s t (pairRequest r u i j L D) where
  I := Tests F (i,0,0) (j,0,0) K H
  finite := by unfold Tests Index; infer_instance
  test := family r u F (i,0,0) (j,0,0) w t
  valid := nonempty _ _ _ _ _ _ _
  sound := by
    have ne : (i,(0 : W),(0 : W)) ≠ (j,0,0) := fun e => diff (Prod.mk.inj e).1
    constructor
    · intro S base a h
      exact supply r u F (i,0,0) (j,0,0) inj rot ne t base (fun x => duplicate W (a x)) h
    · intro E base a c read spec h _
      exact recover r u F (i,0,0) (j,0,0) inj rot ne base read
        (fun x => a x i) (fun x => a x j) (fun x => spec x (i,0,0))
        (fun x => spec x (j,0,0)) (t := t) h

def lockRequest (L : V → Type) (D : Type) : Request L W D :=
  fun a _ => ∀ b x, Constant r (fun y => a y i) b x

noncomputable def lockConstraint [Finite K] :
    Constraint F w s t (lockRequest r i L D) where
  I := Bool × K
  test := ShiftFamily.test (window F w) (Gate.lock (tone F D (i,0,0)) (bothDirs r F))
  valid _ := Ordinary.imageOf_nonempty _
  sound := by
    constructor
    · intro S base a h
      let lab := fun x => duplicate W (a x)
      let e := Bundle.basic F base (replies F lab)
      let v : Idx V W := (i,0,0)
      have read (z : Inputs F W) : tone F D v (output e z) =
          Ordinary.colour (F v).slots (a (origin base z.1) i) (z.2 v).2 := by
        unfold e
        rw [Bundle.read]
        rfl
      apply (locked r F v inj rot t e).mpr
      exact fun b z => hold r F v t e (f := Ordinary.colour (F v).slots)
        read b z.1 (h b z.1) z.2
    · intro E base a c read spec pass _ b x
      by_contra he
      let v : Idx V W := (i,0,0)
      obtain ⟨k,hk⟩ := vary r F v t base read (fun x => a x i) (fun x => spec x v) b x he
      let p : Ports F := update 0 v (0,k)
      exact (fixed_iff _ _ _ _).mp ((locked r F v inj rot t base).mp pass b)
        ⟨(x,p),hk p (by simp [p])⟩

end QuarterTurns.Guard
