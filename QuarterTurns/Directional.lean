import QuarterTurns.GuardAddress

/-! Final interfaces for constraints that require a chosen orientation.
Only nonconstancy on the frame square needs to be established by the
unconditional tests. -/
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
    {m : ℕ} (e : Eigen.Data m) (inc : Sq m →+ W)
    (turn : ∀ p : Sq m, s (inc p) = inc (e.i*p.1,-e.i*p.2)) (i : V)

def Forced :=
  ∀ {S : Set (W × D)} (base : Exact S (offsets w 0)) (a : W → ∀ v, L v),
    (∀ j k, Exact S (fun z : ↥(T j) => spin (Prod.map s t) k z.val)) →
    (∀ x, ok (a x)) →
    (∀ g, (rule g).Condition base (fun x => a (origin base x) (v g)) (target g)) →
    ∃ x p, a (origin base (x-inc p)) i ≠ a (origin base x) i

def InFrame (req : Request L W D) :=
  Constrained w s t ok T rule v target pos (fun _ _ => True)
    (fun a y => req a y ∧ ∃ x, ¬ Constant (diagonal e inc turn) (fun z => a z i) false x)

variable (force : Forced w ok T rule v target inc i) (valid : ∀ h, (T h).Nonempty)

include off bg loc stable make force in
theorem oriented_iff :
    Constrained w s t ok T rule v target pos (fun _ _ => True) req ↔
      InFrame w ok T rule v target pos e inc turn i req := by
  constructor
  · rintro ⟨S,base,a,tests,points,rules,more,planes⟩
    exact chosen M w ok T rule v target pos off bg loc stable make e inc turn i
      ⟨S,base,a,tests,points,rules,⟨more,force base a tests points rules⟩,planes⟩
  · rintro ⟨S,base,a,tests,points,rules,⟨more,_⟩,planes⟩
    exact ⟨S,base,a,tests,points,rules,more,planes⟩

include off bg loc stable make force valid in
theorem directional [Finite H] [Finite C] :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ InFrame w ok T rule v target pos e inc turn i req) := by
  obtain ⟨shape,ne,symm,eq⟩ := combine_with w M ok T rule v target pos off bg loc valid stable make
  exact ⟨shape,ne,symm,eq.trans
    (oriented_iff M w ok T rule v target pos off bg loc stable make e inc turn i force)⟩

include off bg loc stable valid in
theorem program_with {X : Type} [Primcodable X] {P : Queries.Program X} {x : X}
    (F : ∀ i, Ordinary.Data (Alphabet L W i)) (diff : Distinct F)
    (fresh : M.m.Coprime (modulus F)) (prev : Idx V W → Idx V W)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j) (R : Constraint F w s t req)
    (desc : P.Describes x (enlarged F M diff fresh)
      (together F w prev ok T rule v target R.test)) :
    Numerical.Problem (P.data x) ↔ Constrained w s t ok T rule v target pos (fun _ _ => True) req := by
  obtain ⟨inj,rot⟩ := M.input_stable off bg stable
  rw [← Numerical.output_correct]
  exact (desc.correct (valid_with F w prev ok T rule v target R valid)).trans
    (quotient_with F w M diff fresh prev ok T rule v target pos R inj rot cycle off bg loc).symm

end QuarterTurns.Copies
