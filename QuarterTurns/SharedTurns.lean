import QuarterTurns.SharedPosition

/-! Rotating the entire pair of position channels, including the free
outputs on the untested channel. Both tests operate on the same graph. -/
namespace QuarterTurns.PositionSeed
open Function Position Layers Blocks Lift Orbit RotatedClock

variable {p r q a b c d : ℕ} [Fact a.Prime] [Fact b.Prime] [Fact c.Prime] [Fact d.Prime]
    {V I J K M : Type} (A : Eigen.Data a) (B : Eigen.Data b)
    (C : Eigen.Data c) (D : Eigen.Data d)

noncomputable def turnAux (z : Aux q (ZMod c) (ZMod d)) : Aux q (ZMod c) (ZMod d) :=
  let u := C.single.turn (z.1.1,z.2.1.1)
  let v := D.single.turn (z.1.2,z.2.1.2)
  ((u.1,v.1),(u.2,v.2),rot z.2.2)

noncomputable def turnPair :=
  Prod.map (turnSpace (p := p) (r := r) A B) (turnAux (q := q) C D)

def permute (k : Fin 4) (v : Inputs q (ZMod c) (ZMod d)) : Inputs q (ZMod c) (ZMod d) :=
  ((factor C k v.1.1,factor D k v.1.2),spin rot k v.2)

theorem permute_bij [NeZero q] (k : Fin 4) : Bijective (permute (q := q) C D k) := by
  apply Injective.bijective_of_finite
  rintro ⟨⟨x,y⟩,s,t⟩ ⟨⟨x',y'⟩,s',t'⟩ h
  fin_cases k <;> simpa [permute,spin,rot,and_comm] using h

theorem spare_turn [NeZero q] (k : Fin 4) (v : Inputs q (ZMod c) (ZMod d)) :
    spin (turnAux C D) k (spare v) = spare (permute C D k v) := by
  let join := fun z : Sq c × Sq d =>
    ((z.1.1,z.2.1),(z.1.2,z.2.2),spin rot k (high v.2.1,high v.2.2))
  have e : spin (turnAux C D) k (spare v) =
      join (spin C.single.turn k (0,v.1.1),spin D.single.turn k (0,v.1.2)) := by
    fin_cases k <;> rfl
  rw [e,action,action]
  fin_cases k <;> simp [join,spare,permute,signed,spin,rot]

variable [NeZero p] [NeZero r] [NeZero q]
    (L : ZMod c → Seed.Layout V (ZMod a)) (R : ZMod a → Seed.Layout V (ZMod c))
    (src dst : Digit p ≃ V)
    (P : Digit r ≃ Slot I J (ZMod a) (ZMod b)) (Q : Digit q ≃ Slot K M (ZMod c) (ZMod d))
    (m : Clock.Multiplier (ZMod a)) (n : Clock.Multiplier (ZMod b))
    (u : Clock.Multiplier (ZMod c)) (v : Clock.Multiplier (ZMod d))

def firstTest (x : Offsets p r (ZMod a) (ZMod b) × Inputs q (ZMod c) (ZMod d)) :=
  (offsets (Clock.offsets m n false) 0 x.1,spare x.2)

theorem first_turns (k : Fin 4) :
    Exact (pairGraph L R src dst P Q)
      (fun x => spin (turnPair A B C D) k (firstTest m n x)) := by
  let e := Equiv.prodCongr (Equiv.refl (Offsets p r (ZMod a) (ZMod b)))
    (Equiv.ofBijective _ (permute_bij (q := q) C D k))
  intro z
  refine (e.existsUnique_congr ?_).mpr (left L R src dst P Q (clock m n A B k) k z)
  intro x
  have eq : spin (turnPair A B C D) k (firstTest m n x) =
      Prod.map (offsets (clock m n A B k) k) spare (e x) := by
    refine Eq.trans (b := (spin (turnSpace A B) k (firstTest m n x).1,
      spin (turnAux C D) k (firstTest m n x).2)) ?_
      (Prod.ext (physical m n A B k x.1) (spare_turn C D k x.2))
    fin_cases k <;> rfl
  exact iff_of_eq (congrArg (fun w => z - w ∈ pairGraph L R src dst P Q) eq)

theorem second_turns (agree : ∀ a c v, (L c).move a v = (R a).move c v) (k : Fin 4) :
    Exact (pairGraph L R src dst P Q)
      (fun x => spin (turnPair A B C D) k (flip (firstTest u v x))) := by
  intro z
  simp_rw [mirror L R src dst P Q agree]
  have eq (x : Offsets p q (ZMod c) (ZMod d) × Inputs r (ZMod a) (ZMod b)) :
      flip (z - spin (turnPair A B C D) k (flip (firstTest u v x))) =
        flip z - spin (turnPair C D A B) k (firstTest u v x) := by
    fin_cases k <;> rfl
  simp_rw [eq]
  exact first_turns C D A B R L src dst Q P u v k (flip z)

end QuarterTurns.PositionSeed
