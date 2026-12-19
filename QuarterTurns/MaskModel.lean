import QuarterTurns.MaskSignals

/-! Quotient certificates before encoding by lists. The forward
witness is unconditional. The reverse side must expose the source
masks for each solution whose bar partition exists. -/
namespace QuarterTurns.Mask
open Function Layers Lift Orbit

structure Model (d : Rectangles.Data) where
  G : Type
  [group : AddCommGroup G]
  [finite : Fintype G]
  A : Type
  B : Type
  H : Type
  M : Layer G A B H
  positive : 0 < M.m
  I : Type
  [finiteI : Fintype I]
  tests : I → Finset G
  first : I
  valid : ∀ i, (tests i).Nonempty
  base : ∀ g, g ∈ tests first ↔ ∃ b, M.offset b = g
  forward : ∃ (E : Set G) (r : Exact E M.offset),
    (∀ i k, Exact E (fun y : ↥(tests i) => spin M.turn k y.val)) ∧
    ∀ a, Supports d (M.record r a)
  reverse : ∀ E : Set G, (∀ i k, Exact E (fun y : ↥(tests i) => spin M.turn k y.val)) →
    Partition M.d (M.π ⁻¹' E) → Decodes M E d ∨ Decodes M (M.turn ⁻¹' E) d

attribute [instance] Model.group Model.finite Model.finiteI
end QuarterTurns.Mask

namespace QuarterTurns.Copies
open Function Layers Channel Bundle Read Lift Orbit
variable {V A H C W D B Z : Type} {L : V → Type}
    [AddCommGroup W] [AddCommGroup D] [Nontrivial W]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] [Fintype B] [Fintype D]
    (F : ∀ i, Ordinary.Data (Alphabet L W i))
    (M : Layer (W × D) A (B × D) Z)
    (distinct : Distinct F) (fresh : M.m.Coprime (modulus F))
    (w : B → W) {s : W ≃+ W} {t : D ≃+ D} (prev : Idx V W → Idx V W)
    (ok : (∀ v, L v) → Prop) (T : H → Finset (W × D))
    (rule : C → Rule s t) (v : C → V) (target : ∀ g, L (v g))
    (pos : A → Cell → W) {req : Request L W D} (R : Constraint F w s t req)
    (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (off : M.offset = offsets w 0) (bg : M.turn = Prod.map s t)
    (loc : ∀ a x, M.target a + M.π ((M.d : ℤ) • x) = (pos a x,0))
    [Nonempty B]

open Guard Mask
variable {m : ℕ} (e : Eigen.Data m) (inc : Sq m →+ W)
    (turn : ∀ p : Sq m, s (inc p) = inc (e.i*p.1,-e.i*p.2)) (i : V)
    (force : Forced w ok T rule v target inc i)
    (valid : ∀ h, (T h).Nonempty) {d : Rectangles.Data}

include force valid off bg loc in
theorem model [Finite H] [Finite C] [Nonempty A] (stable : M.Stable)
    (make : ∀ F : ∀ i, Ordinary.Data (Alphabet L W i), Nonempty (Constraint F w s t req))
    (given : Ready w ok T rule v target pos d req)
    (back : ∀ {G I J K : Type} [AddCommGroup G] (N : Layer G I J K) (E : Set G),
      Constrained w s t ok T rule v target pos (fun _ _ => True)
        (fun a y => req a y ∧
          (∃ x, ¬ Constant (diagonal e inc turn) (fun z => a z i) false x) ∧ FollowsEither N E pos a) →
        Decodes N E d ∨ Decodes N (N.turn ⁻¹' E) d) : Nonempty (Model d) := by
  obtain ⟨inj,rot⟩ := M.input_stable off bg stable
  obtain ⟨data,diff,cop⟩ := Bundle.supply (J := Alphabet L W) M.m M.positive_modulus
  obtain ⟨f,hf⟩ := Bundle.cycle (ι := Idx V W)
  obtain ⟨r⟩ := make data
  let N := enlarged data M diff cop
  let _ := Fintype.ofFinite r.I
  let _ := @Fintype.ofFinite _ (index_finite data f ok rule v target (H := H))
  refine ⟨{ G := Ambient data W D, A := A × Ports data, B := B × Outputs data D
            H := Z × Ports data × Ports data, M := N
            positive := Nat.mul_pos M.positive_modulus (layer data diff).pos
            I := Index data f ok rule v target H ⊕ r.I
            tests := together data w f ok T rule v target r.test
            first := .inl (.inl none)
            valid := valid_with data w f ok T rule v target r valid
            base := ?_
            forward := attach_ready data M diff cop w f ok T rule v target pos r inj rot hf
              off bg loc given
            reverse := ?_ }⟩
  · intro g
    change g ∈ Ordinary.imageOf (offsets (window data w) 0) ↔ _
    rw [enlarged_offset data M diff cop off]
    simp [Ordinary.imageOf]
  · intro E pass part
    exact back N E (oriented_read data M diff cop w f ok T rule v target pos r inj rot hf
      off bg loc e inc turn i force pass part)

end QuarterTurns.Copies
