import QuarterTurns.CompiledTile

/-! Composition of extra restrictions on the selected ordinary symbols
and seed outputs. Each restriction contributes a finite family of tests. -/
namespace QuarterTurns.Copies
open Function Layers Channel Bundle Read Lift Orbit
variable {V A H C W D B Z : Type} {L : V → Type}
    [AddCommGroup W] [AddCommGroup D] [Nontrivial W]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] [Fintype B] [Fintype D]
    (F : ∀ i, Ordinary.Data (Alphabet L W i))
    (w : B → W) (s : W ≃+ W) (t : D ≃+ D)

abbrev Request (L : V → Type) (W D : Type) := (W → ∀ v, L v) → (W → D) → Prop

structure Constraint (req : Request L W D) where
  I : Type
  [finite : Finite I]
  test : I → Finset (Ambient F W D)
  valid : ∀ i, (test i).Nonempty
  sound : Implements F w req (Accepts F test s t)

attribute [instance] Constraint.finite

variable {F w s t}

noncomputable def Constraint.all {R : Type} [Finite R] {req : R → Request L W D}
    (c : ∀ j, Constraint F w s t (req j)) :
    Constraint F w s t (fun a y => ∀ j, req j a y) where
  I := Σ j, (c j).I
  test p := (c p.1).test p.2
  valid p := (c p.1).valid p.2
  sound := by
    constructor
    · intro S base a h p
      exact (c p.1).sound.supply base a (h p.1) p.2
    · intro E base a u read spec checks p j
      exact (c j).sound.recover base a u read spec (fun i => checks ⟨j,i⟩) p

variable (F) (M : Layer (W × D) A (B × D) Z)
    (distinct : Distinct F) (fresh : M.m.Coprime (modulus F))
    (w) (prev : Idx V W → Idx V W)
    (ok : (∀ v, L v) → Prop) (T : H → Finset (W × D))
    (rule : C → Rule s t) (v : C → V) (target : ∀ g, L (v g))
    (pos : A → Cell → W) {req : Request L W D} (R : Constraint F w s t req)
    (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (off : M.offset = offsets w 0) (bg : M.turn = Prod.map s t)
    (loc : ∀ a x, M.target a + M.π ((M.d : ℤ) • x) = (pos a x,0))
    [Nonempty B]

include inj rot cycle off bg loc in
theorem track (demand : Request L W D) (mark : Set (Ambient F W D) → Prop)
    (impl : Implements F w demand (fun E => Accepts F R.test s t E ∧ mark E)) :
    Constrained w s t ok T rule v target pos (fun _ _ => True) demand ↔
    ∃ E : Set (Ambient F W D),
      (∀ i k, Exact E (fun y : ↥(together F w prev ok T rule v target R.test i) =>
        spin (enlarged F M distinct fresh).turn k y.val)) ∧ mark E ∧
      Partition (enlarged F M distinct fresh).d ((enlarged F M distinct fresh).π ⁻¹' E) := by
  rw [compile_tracking F w prev ok T rule v target pos _ _ _ _ inj rot cycle impl,
    enlarged_turn F M distinct fresh bg]
  have iff (E : Set (Ambient F W D)) (b : Exact E (offsets (window F w) 0)) :=
    (enlarged F M distinct fresh).entry_iff (enlarged_offset F M distinct fresh off)
      (pos := fun a z => (pos a.1 z,a.2))
      (fun a => enlarged_target F M distinct fresh loc a.1 a.2) b
  constructor
  · rintro ⟨E,b,h,m,planes⟩
    refine ⟨E,h,m,(iff E b).mpr ?_⟩
    rintro ⟨a,p⟩
    exact (planes a p).imp (fun _ h => h.2)
  · rintro ⟨E,h,m,part⟩
    have b : Exact E (offsets (window F w) 0) :=
      Ordinary.of_image (Channel.injective (window_inj F inj) _) (h (.inl (.inl none)) 0)
    exact ⟨E,b,h,m,fun a p => ((iff E b).mp part (a,p)).imp (fun _ u => ⟨trivial,u⟩)⟩

include inj rot cycle off bg loc in
theorem quotient_with :
    Constrained w s t ok T rule v target pos (fun _ _ => True) req ↔
    ∃ E : Set (Ambient F W D),
      (∀ i k, Exact E (fun y : ↥(together F w prev ok T rule v target R.test i) =>
        spin (enlarged F M distinct fresh).turn k y.val)) ∧
      Partition (enlarged F M distinct fresh).d ((enlarged F M distinct fresh).π ⁻¹' E) := by
  have impl : Implements F w req (fun E => Accepts F R.test s t E ∧ True) :=
    ⟨fun b a h => ⟨R.sound.supply b a h,trivial⟩,
      fun b a c hc spec e => R.sound.recover b a c hc spec e.1⟩
  simpa only [true_and] using
    track F w M distinct fresh prev ok T rule v target pos R inj rot cycle off bg loc _ _ impl

variable (valid : ∀ h, (T h).Nonempty)

include valid in
omit [Nontrivial W] [Nonempty V] in
theorem valid_with (i) : (together F w prev ok T rule v target R.test i).Nonempty := by
  rcases i with i|i
  · exact nonempty _ _ _ _ _ _ _ _ valid i
  · exact R.valid i

include inj rot cycle off bg loc valid in
theorem numerical_with {deck : Certificate.Deck} (hm : 0 < M.m)
    (lists : Numerical.Lists (enlarged F M distinct fresh) deck
      (together F w prev ok T rule v target R.test)) :
    let N := enlarged F M distinct fresh
    Numerical.Problem (N.m,N.d,deck) ↔
      Constrained w s t ok T rule v target pos (fun _ _ => True) req := by
  have posM : 0 < (enlarged F M distinct fresh).m := Nat.mul_pos hm (layer F distinct).pos
  have rows := valid_with F w prev ok T rule v target R valid
  apply (Numerical.legal_iff _ (lists.legal posM rows)).symm.trans
  exact (lists.correct posM rows).trans
    (quotient_with F w M distinct fresh prev ok T rule v target pos R inj rot cycle off bg loc).symm

include off bg loc valid in
theorem combine_with [Finite H] [Finite C] [Nonempty A] (stable : M.Stable)
    (make : ∀ F : ∀ i, Ordinary.Data (Alphabet L W i), Nonempty (Constraint F w s t req)) :
    ∃ T' : Shape, T' ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ T' ↔ x ∈ T') ∧
      (Tiles T' ↔ Constrained w s t ok T rule v target pos (fun _ _ => True) req) := by
  obtain ⟨inj,rot⟩ := M.input_stable off bg stable
  obtain ⟨data,diff,cop⟩ := Bundle.supply (J := Alphabet L W) M.m M.positive_modulus
  obtain ⟨f,hf⟩ := Bundle.cycle (ι := Idx V W)
  obtain ⟨R⟩ := make data
  let old := batch data M diff cop w f ok T rule v target valid
  let : Fintype (Index data f ok rule v target H) := old.finiteI
  let := Fintype.ofFinite R.I
  let b : Batch := { old with
    I := Index data f ok rule v target H ⊕ R.I
    finiteI := inferInstance
    first := .inl (.inl none)
    test := together data w f ok T rule v target R.test
    nonempty := valid_with data w f ok T rule v target R valid }
  exact ⟨b.plan.tile,b.nonempty_tile,b.plan.central_tile,b.correct.trans
    (quotient_with data w M diff cop f ok T rule v target pos R inj rot hf off bg loc).symm⟩

end QuarterTurns.Copies
