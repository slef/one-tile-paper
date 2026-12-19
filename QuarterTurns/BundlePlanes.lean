import QuarterTurns.BundleCopies
import QuarterTurns.RuleTransfer

/-! Equivalence for adding ordinary variables, their pointwise relation,
conditional restrictions on seed activity,
and all their respecting bar planes to a background family of tests. -/
namespace QuarterTurns.Copies
open Function Channel Lift Bundle Read Extension Orbit
variable {V A H C W D B : Type} {L : V → Type}
    [AddCommGroup W] [AddCommGroup D] [Nontrivial W]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] [Fintype B] [Fintype D]
    (F : ∀ i, Ordinary.Data (Alphabet L W i))
    (w : B → W) (s : W ≃+ W) (t : D ≃+ D) (prev : Idx V W → Idx V W)
    (ok : (∀ v, L v) → Prop) (T : H → Finset (W × D))
    (rule : C → Rule s t) (v : C → V) (target : ∀ g, L (v g))
    (pos : A → Cell → W) (good : A → Set (Bool × Cell) → Prop)

def Labeled :=
  ∃ (S : Set (W × D)) (base : Exact S (offsets w 0)) (a : W → ∀ v, L v),
    (∀ i k, Exact S (fun x : ↥(T i) => spin (Prod.map s t) k x.val)) ∧
    (∀ x, ok (a x)) ∧
    (∀ g, (rule g).Condition base (fun x => a (origin base x) (v g)) (target g)) ∧
    ∀ i, ∃ U, good i U ∧
      Respects (fun z => (entry base (pos i z),a (origin base (pos i z)))) U

def Encoded :=
  ∃ (E : Set (Ambient F W D)) (base : Exact E (offsets (window F w) 0)),
    Checks F w prev (legal ok) s t E ∧
    (∀ i, checks s t (AddEquiv.piCongrRight (fun i => (F i).input))
      (AddEquiv.piCongrRight (fun i => (F i).outputTurn)) (T i) E) ∧
    (∀ g, (rule g).Tests F (v g,0,0) (target g) w E) ∧
    ∀ i p, ∃ U, good i U ∧ Respects (fun z => entry base (pos i z,p)) U

theorem compiler [Nonempty B] (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j) :
    Labeled w s t ok T rule v target pos good ↔ Encoded F w s t prev ok T rule v target pos good := by
  constructor
  · rintro ⟨S,base,a,tests,valid,conditions,planes⟩
    let lab := fun x => duplicate W (a x)
    let f := replies F lab
    refine ⟨attach S f,Bundle.basic F base f,?_,fun i => lift_test S f _ _ _ _ _ (tests i),?_,?_⟩
    · apply (checks_iff _ _ _ _ _ _ inj rot _).mpr
      exact ⟨Bundle.basic F base f,attached F base lab prev (legal ok) inj rot cycle
        (fun x => ⟨_,valid x,rfl⟩)⟩
    · exact fun g => (rule g).supply F (v g,0,0) (target g) inj rot base lab (conditions g)
    · intro i p
      obtain ⟨U,hg,hu⟩ := planes i
      exact ⟨U,hg,attached_plane F base p a (fun u => replies F (fun _ : Unit =>
        duplicate W u) ()) hu⟩
  · rintro ⟨E,base,h,tests,conditions,planes⟩
    obtain ⟨a,p,c,valid,hc,spec,sep⟩ := separate F prev ok inj rot cycle base
      (((checks_iff _ _ _ _ _ _ inj rot _).mp h).2)
    obtain ⟨b⟩ := ‹Nonempty B›
    refine ⟨slice E p,project F base p,fun x => a (x+w b),
      fun i k => project_test _ _ _ _ _ (tests i) p k,fun _ => valid _,?_,?_⟩
    · intro g
      have eq (x) : a (origin (project F base p) x + w b) = a x :=
        sep _ _ (same_record F base p x b)
      simp only [eq]
      exact (rule g).recover F (v g,0,0) (target g) inj rot base hc
        (fun x => a x (v g)) (fun x => spec x (v g,0,0)) (conditions g) p
    intro i
    obtain ⟨U,hg,hu⟩ := planes i p
    exact ⟨U,hg,projected_plane F base p a sep b hu⟩

end QuarterTurns.Copies
