import QuarterTurns.MaskCheck

/-! Retain the equality relation of each bar plane through attachment.
All tests and masks of the forward witness are finite, even though a
respecting bar partition may be aperiodic. -/
namespace QuarterTurns.Layers.Layer
open Function Channel Bundle Lift
variable {W B D A Z : Type} [AddCommGroup W] [AddCommGroup D]
    (M : Layer (W × D) A (B × D) Z) {w : B → W} {pos : A → Cell → W}
    {E : Set (W × D)}

theorem reads_entry (off : M.offset = offsets w 0)
    (loc : ∀ a x, M.target a + M.π ((M.d : ℤ) • x) = (pos a x,0))
    (base : Exact E (offsets w 0)) (b : Exact E M.offset) (a : A) (x y : Cell) :
    M.record b a x = M.record b a y ↔ entry base (pos a x) = entry base (pos a y) := by
  have eq (z) : M.record b a z = Channel.record base (pos a z) := by
    symm
    apply (M.record_iff b _ _ _).mp
    rw [loc,off]
    exact (base _).exists.choose_spec
  simp [eq,entry,output,Prod.ext_iff]

end QuarterTurns.Layers.Layer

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

def Ready (d : Rectangles.Data) (req : Request L W D) :=
  ∃ (S : Set (W × D)) (base : Exact S (offsets w 0)) (a : W → ∀ v, L v),
    (∀ i k, Exact S (fun x : ↥(T i) => spin (Prod.map s t) k x.val)) ∧
    (∀ x, ok (a x)) ∧
    (∀ g, (rule g).Condition base (fun x => a (origin base x) (v g)) (target g)) ∧
    req (fun x => a (origin base x)) (output base) ∧
    ∀ i, Mask.Supports d (fun z => (entry base (pos i z),a (origin base (pos i z))))

include inj rot cycle off bg loc in
omit [Nonempty B] in
theorem attach_ready {d : Rectangles.Data} (h : Ready w ok T rule v target pos d req) :
    let N := enlarged F M distinct fresh
    ∃ (E : Set (Ambient F W D)) (base : Exact E N.offset),
      (∀ i k, Exact E (fun y : ↥(together F w prev ok T rule v target R.test i) =>
        spin N.turn k y.val)) ∧ ∀ a, Mask.Supports d (N.record base a) := by
  obtain ⟨S,base,a,tests,points,rules,need,planes⟩ := h
  let lab := fun x => duplicate W (a x)
  let f := replies F lab
  let N := enlarged F M distinct fresh
  let E := Extension.attach S f
  have first := Bundle.basic F base f
  have o := enlarged_offset F M distinct fresh off
  have b : Exact E N.offset := o.symm ▸ first
  refine ⟨E,b,?_,?_⟩
  · rw [enlarged_turn F M distinct fresh bg]
    rintro ((x|j|⟨g,x⟩)|i)
    · exact ((checks_iff _ _ _ _ _ _ inj rot _).mpr
        ⟨first,attached F base lab prev (legal ok) inj rot cycle (fun x => ⟨_,points x,rfl⟩)⟩) x
    · exact Extension.lift_test S f _ _ _ _ _ (tests j)
    · exact ((rule g).checks _ _ _ _ _).mp
        ((rule g).supply F (v g,0,0) (target g) inj rot base lab (rules g)) x
    · exact R.sound.supply base a need i
  · rintro ⟨i,p⟩
    apply (planes i).factor
    intro x y he
    apply (N.reads_entry o (pos := fun a z => (pos a.1 z,a.2))
      (fun a => enlarged_target F M distinct fresh loc a.1 a.2) first b (i,p) x y).mpr
    have eq (z : W) : entry first (z,p) =
        ((entry base z).1,(entry base z).2,f (origin base z) p) := by
      have mem : ((z,p)-window F w (entry base z).1,
          (entry base z).2,f (origin base z) p) ∈ E :=
        ⟨(Channel.basic base z _ _).mpr ⟨rfl,rfl⟩,by simp [window,entry,origin]⟩
      obtain ⟨e,g⟩ := (Channel.basic first _ _ _).mp mem
      exact Prod.ext e.symm g.symm
    obtain ⟨e,g⟩ := Prod.mk.inj he
    rw [eq,eq,e]
    exact Prod.ext rfl (Prod.ext rfl (congrArg (fun u => Bundle.replies F (fun _ : Unit => duplicate W u) () p) g))

end QuarterTurns.Copies
