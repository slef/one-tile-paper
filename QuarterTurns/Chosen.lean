import QuarterTurns.Marked
import QuarterTurns.GuardFamily

/-! One orientation for all constraints, chosen by the decoded frame
symbol. This choice preserves every bar plane and the old seed tests. -/
namespace QuarterTurns.Copies
open Function Layers Channel Bundle Read Lift Orbit Guard
variable {V A H C W D B Z : Type} {L : V → Type}
    [AddCommGroup W] [AddCommGroup D] [Nontrivial W]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] [Fintype B] [Fintype D]
    (M : Layer (W × D) A (B × D) Z)
    (w : B → W) {s : W ≃+ W} {t : D ≃+ D}
    (ok : (∀ v, L v) → Prop) (T : H → Finset (W × D))
    (rule : C → Rule s t) (v : C → V) (target : ∀ g, L (v g))
    (pos : A → Cell → W) {req : Request L W D}
    (off : M.offset = offsets w 0) (bg : M.turn = Prod.map s t)
    (loc : ∀ a x, M.target a + M.π ((M.d : ℤ) • x) = (pos a x,0))
    [Nonempty B] [Nonempty A] (stable : M.Stable)
    (make : ∀ F : ∀ i, Ordinary.Data (Alphabet L W i), Nonempty (Constraint F w s t req))

include off bg loc stable make

theorem turn_constraint (P Q : (W → ∀ v, L v) → Prop)
    (transfer : ∀ a z, P a → Q (fun x => a (s x-z))) :
    Constrained w s t ok T rule v target pos (fun _ _ => True) (fun a y => req a y ∧ P a) →
    Constrained w s t ok T rule v target pos (fun _ _ => True) (fun a y => req a y ∧ Q a) := by
  obtain ⟨inj,rot⟩ := M.input_stable off bg stable
  obtain ⟨F,diff,cop⟩ := Bundle.supply (J := Alphabet L W) M.m M.positive_modulus
  obtain ⟨prev,cycle⟩ := Bundle.cycle (ι := Idx V W)
  obtain ⟨R⟩ := make F
  have tr := track F w M diff cop prev ok T rule v target pos R inj rot cycle off bg loc
  rw [tr _ _ (marked_implements F w P R),tr _ _ (marked_implements F w Q R)]
  rintro ⟨E,tests,marked,bars⟩
  let N := enlarged F M diff cop
  have pass : ∀ i k, Exact (N.turn ⁻¹' E)
      (fun y : ↥(together F w prev ok T rule v target R.test i) => spin N.turn k y.val) :=
    fun i => Rotation.rotate_exact N (tests i)
  refine ⟨N.turn ⁻¹' E,pass,?_,by rw [Rotation.preimage]; exact Rotation.partition bars⟩
  obtain ⟨z,f,hf⟩ := rot
  have base : Exact (N.turn ⁻¹' E) (offsets (window F w) 0) :=
    Ordinary.of_image (Channel.injective (window_inj F inj) _) (pass (.inl (.inl none)) 0)
  rw [show N.turn = _ from enlarged_turn F M diff cop bg] at base ⊢
  exact turn_marked F w P hf Q (fun a => transfer a z) marked base

variable {m : ℕ} (e : Eigen.Data m) (inc : Sq m →+ W)
    (turn : ∀ p : Sq m, s (inc p) = inc (e.i*p.1,-e.i*p.2)) (i : V)

/-- Nonconstancy somewhere on the frame square is enough. Select the
diagonal as the active direction, rotating the entire witness if needed. -/
theorem chosen
    (h : Constrained w s t ok T rule v target pos (fun _ _ => True)
      (fun a y => req a y ∧ ∃ x p, a (x-inc p) i ≠ a x i)) :
    Constrained w s t ok T rule v target pos (fun _ _ => True)
      (fun a y => req a y ∧ ∃ x, ¬ Constant (diagonal e inc turn) (fun z => a z i) false x) := by
  let live := fun (b : Bool) (a : W → ∀ v, L v) =>
    ∃ x, ¬ Constant (diagonal e inc turn) (fun z => a z i) b x
  obtain ⟨S,base,a,tests,valid,rules,⟨more,x,p,ne⟩,planes⟩ := h
  let read := fun z => a (origin base z)
  by_cases yes : live false read
  · exact ⟨S,base,a,tests,valid,rules,⟨more,yes⟩,planes⟩
  have alt : live true read := by
    obtain ⟨k,l,rfl⟩ := span e p
    have same : Constant (diagonal e inc turn) (fun z => read z i) false x :=
      by_contra fun no => yes ⟨x,no⟩
    refine ⟨x - inc (k,k),fun fixed => ne ?_⟩
    rw [map_add,← sub_sub]
    exact (fixed l).trans (same k)
  apply turn_constraint M w ok T rule v target pos off bg loc stable make (live true) (live false) _
    ⟨S,base,a,tests,valid,rules,⟨more,alt⟩,planes⟩
  rintro g z ⟨y,no⟩
  obtain ⟨u,hu⟩ := s.surjective (y+z)
  refine ⟨u,fun fixed => no (fun k => ?_)⟩
  have eq := fixed k
  change g (s (u-inc (k,k))-z) i = g (s u-z) i at eq
  rw [map_sub,turn,hu,add_sub_right_comm,add_sub_cancel_right,add_sub_cancel_right] at eq
  exact eq

end QuarterTurns.Copies
