import QuarterTurns.OrdinaryTurns

/-! Invariance tests that leave the private output free. Applied to
clock shifts, they remove all clock dependence from the observed colour. -/
namespace QuarterTurns.Channel
open Function Lift
variable {G P D T : Type} [AddCommGroup G] [AddCommGroup P] [AddCommGroup D]
    {w : T → G} {E : Set (G × P × D)} (base : Exact E (offsets w 0))

theorem first_equation (f : P → G) :
    Exact E (offsets w (fun e => f e.1)) ↔
      ∀ z, Bijective (fun e => e + (output base (z-f e)).1) := by
  rw [equation base]
  apply forall_congr'
  intro z
  constructor
  · intro pass
    constructor
    · intro a b eq
      have h := pass.1 (a₁ := (a,-(output base (z-f a)).2))
        (a₂ := (b,-(output base (z-f b)).2)) (Prod.ext eq (by simp))
      exact (Prod.mk.inj h).1
    · intro y
      obtain ⟨⟨a,b⟩,h⟩ := pass.2 (y,0)
      exact ⟨a,congrArg Prod.fst h⟩
  · intro pass
    constructor
    · rintro ⟨a,b⟩ ⟨u,v⟩ h
      obtain rfl := pass.1 (a₁ := a) (a₂ := u) (congrArg Prod.fst h)
      exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd h :
        b+(output base (z-f a)).2 = v+(output base (z-f a)).2))
    · rintro ⟨y,d⟩
      obtain ⟨a,h⟩ := pass.2 y
      exact ⟨(a,d-(output base (z-f a)).2),Prod.ext h (sub_add_cancel _ _)⟩

theorem ignore (g : G) :
    Exact E (offsets w (fun e => shift g e.1)) ↔
      ∀ z, (output base (z-g)).1 = (output base z).1 := by
  let c := fun z => (output base z).1
  rw [first_equation base,← show (∀ z, output (direct_exact c) (z-g) =
      output (direct_exact c) z) ↔ ∀ z, (output base (z-g)).1 = (output base z).1 by
        simp only [direct_read,c]]
  rw [← invariance (direct_exact c),equation (direct_exact c)]
  simp only [direct_read,c]

end QuarterTurns.Channel

namespace QuarterTurns.Ordinary
open Blocks Channel Lift
variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]

noncomputable def ignoreOffsets (g : A × B) : Unit × (A × B) × D → Space A B D :=
  offsets (fun _ => 0) (fun e => shift (g,0) e.1)

theorem ignores {E : Set (Space A B D)} (base : Exact E (offsets (fun _ : Unit => 0) 0)) :
    (∀ g : A × B, Exact E (ignoreOffsets g)) ↔
      ∀ s k, (output base (s,k)).1 = (output base (0,k)).1 := by
  simp_rw [ignoreOffsets,Channel.ignore base]
  constructor
  · intro h s k
    simpa using (h s (s,k)).symm
  · rintro h g ⟨s,k⟩
    simp only [Prod.mk_sub_mk,sub_zero]
    exact (h _ _).trans (h _ _).symm

variable {J : Type} [DecidableEq J] {I H K : J → Type} [∀ i, AddCommGroup (K i)]
    (P : ∀ j, K j ≃ Slot (I j) (H j) A B) (j : J)

theorem ignore_graph (g : A × B) : Exact (graph P j) (ignoreOffsets g) := by
  refine (ignores (direct_exact (fun x : (A × B) × (∀ i, K i) => view P j x.1 x.2))).mpr ?_ g
  simp only [direct_read,view,forall_const]

section
variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field L] [Fintype L] [DecidableEq L]
    (a : Clock.Multiplier F) (b : Clock.Multiplier L)
    [Fintype J] [Fintype (∀ j, K j)]

omit [DecidableEq J] in
theorem force {E : Set (Space F L (∀ i, K i))}
    (base : Exact E (offsets (fun _ : Unit => 0) 0))
    (fixed : ∀ g : F × L, Exact E (ignoreOffsets g))
    (pass : Exact E (lineOffsets (Clock.offsets a b false) (∀ i, K i))) :
    ∃ j, Symbol.Uses (fun k => (output base (0,k)).1) j := by
  apply live a b base _ pass 0 _ (fun k => -k)
  intro d k
  simpa [move] using (ignores base).mp fixed (-(Clock.offsets a b false).ρ d) (-k)

end

open RotatedClock Orbit

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (X : Eigen.Data p) (Y : Eigen.Data q) (u : D ≃+ D)

def reindex : Equiv.Perm (Unit × (ZMod p × ZMod q) × D) :=
  (Equiv.refl Unit).prodCongr
    (((unit X).toEquiv.prodCongr (unit Y).toEquiv).prodCongr
      (u.toEquiv.trans (Equiv.neg D)))

def advanceClock (g : ZMod p × ZMod q) := (X.i*g.1,Y.i*g.2)

theorem one_ignore (g : ZMod p × ZMod q) (x : Unit × (ZMod p × ZMod q) × D) :
    turn X Y u (ignoreOffsets g x) =
      ignoreOffsets (advanceClock X Y g) (reindex X Y u x) := by
  rcases x with ⟨_,⟨s,t⟩,k⟩
  have zero : ((unit X).toEquiv s,(unit Y).toEquiv t) = 0 ↔ (s,t) = 0 := by
    simp [Prod.ext_iff]
  simp only [ignoreOffsets,offsets,shift,zero_add,turn,one_turn,reindex,
    Equiv.prodCongr_apply,Prod.map_apply,zero,advanceClock]
  split <;> simp [unit]

theorem ignore_turns {E : Set (Space (ZMod p) (ZMod q) D)}
    (pass : ∀ g : ZMod p × ZMod q, Exact E (ignoreOffsets g))
    (k : Fin 4) (g : ZMod p × ZMod q) :
    Exact E (fun x => spin (turn X Y u) k (ignoreOffsets g x)) := by
  have more (f : Space (ZMod p) (ZMod q) D → Space (ZMod p) (ZMod q) D)
      (h : ∀ t, Exact E (fun x => f (ignoreOffsets t x))) (t : ZMod p × ZMod q) :
      Exact E (fun x => f (turn X Y u (ignoreOffsets t x))) := by
    intro z
    refine ((reindex X Y u).existsUnique_congr ?_).mpr (h (advanceClock X Y t) z)
    intro x
    simp only [one_ignore]
  have h := more id pass
  have hh := more _ h
  have hhh := more (fun z => turn X Y u (turn X Y u z)) hh
  fin_cases k
  · exact pass g
  · exact h g
  · exact hh g
  · exact hhh g

end QuarterTurns.Ordinary
