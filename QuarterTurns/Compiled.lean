import QuarterTurns.BundlePlanes

/-! All tests for the ordinary variables and the conditional seed
rules, in a single finite family with no symbol witnesses. -/
namespace QuarterTurns
open Function Channel Lift Bundle Read Extension Orbit
namespace Bundle.Rule
variable {ι W D B : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (J i)) {s : W ≃+ W} {t : D ≃+ D}
    (R : Rule s t) (i : ι) (j : J i)

abbrev Index := Ports F ⊕ R.L ⊕ ((R.Q → (F i).Digit j) × ((F i).Tone → R.L))

variable [DecidableEq ι] [∀ i, DecidableEq (J i)] [Fintype B] [Fintype D]
    [Fintype ι] [∀ i, Fintype (J i)] (w : B → W)

omit [DecidableEq ι] [∀ i, DecidableEq (J i)] [Fintype D] in
open scoped Classical in
theorem finite : Finite (R.Index F i j) := by
  have : Fintype (R.Q → (F i).Digit j) := inferInstance
  unfold Index
  infer_instance

noncomputable def family : R.Index F i j → Finset (Ambient F W D)
  | .inl p => ShiftFamily.test (window F w) (Gate.lock (R.seed F)
      (fun p : Ports F => ((0 : W),p))) p
  | .inr (.inl l) => ShiftFamily.test (window F w) (Gate.lock (tone F D i) (R.step F)) l
  | .inr (.inr f) => ShiftFamily.test (window F w)
      (Gate.shifts (R.both F i) (R.move F i j)) f

theorem nonempty [Nonempty B] (x : R.Index F i j) : (R.family F i j w x).Nonempty := by
  rcases x with _|_|_ <;> exact Ordinary.imageOf_nonempty _

theorem checks (E : Set (Ambient F W D)) :
    R.Tests F i j w E ↔ ∀ x k, Exact E (fun y : ↥(R.family F i j w x) =>
      spin (Prod.map (σ F s) (τ F t)) k y.val) := by
  constructor
  · rintro ⟨a,b,c⟩ (x|x|x)
    · exact a x
    · exact b x
    · exact c x
  · exact fun h => ⟨fun p => h (.inl p),fun l => h (.inr (.inl l)),fun f => h (.inr (.inr f))⟩

end Bundle.Rule
namespace Copies

variable {V A H C W D B : Type} {L : V → Type}
    [AddCommGroup W] [AddCommGroup D] [Nontrivial W]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] [Fintype B] [Fintype D]
    (F : ∀ i, Ordinary.Data (Alphabet L W i))
    (w : B → W) {s : W ≃+ W} {t : D ≃+ D} (prev : Idx V W → Idx V W)
    (ok : (∀ v, L v) → Prop) (T : H → Finset (W × D))
    (rule : C → Rule s t) (v : C → V) (target : ∀ g, L (v g))
    (pos : A → Cell → W) (good : A → Set (Bool × Cell) → Prop)

abbrev Index (H : Type) := Bundle.Index F prev (legal ok) W ⊕ H ⊕
  (Σ g, (rule g).Index F (v g,0,0) (target g))

omit [Nontrivial W] [Nonempty V] [Fintype D] in
theorem index_finite [Finite H] [Finite C] : Finite (Index F prev ok rule v target H) := by
  have := Bundle.index_finite F prev (legal ok) (W := W)
  have each (g) := (rule g).finite F (v g,0,0) (target g)
  unfold Index
  infer_instance

noncomputable def family : Index F prev ok rule v target H → Finset (Ambient F W D)
  | .inl x => Bundle.family F w prev (legal ok) D x
  | .inr (.inl h) => Extension.test (T h) (Ports F) (Ports F)
  | .inr (.inr ⟨g,x⟩) => (rule g).family F (v g,0,0) (target g) w x

omit [Nontrivial W] [Nonempty V] in
theorem nonempty [Nonempty B] (valid : ∀ h, (T h).Nonempty) (x) :
    (family F w prev ok T rule v target x).Nonempty := by
  rcases x with x|h|⟨g,x⟩
  · exact Bundle.nonempty _ _ _ _ _
  · exact Extension.nonempty _ (valid h)
  · exact Rule.nonempty _ _ _ _ _ _

def Solves (E : Set (Ambient F W D)) :=
  ∀ x k, Exact E (fun y : ↥(family F w prev ok T rule v target x) =>
    spin (Prod.map (σ F s) (τ F t)) k y.val)

theorem compile [Nonempty B] (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j) :
    Labeled w s t ok T rule v target pos good ↔
    ∃ (E : Set (Ambient F W D)) (base : Exact E (offsets (window F w) 0)),
      Solves F w prev ok T rule v target E ∧
      ∀ i p, ∃ U, good i U ∧ Respects (fun z => entry base (pos i z,p)) U := by
  rw [compiler F w s t prev ok T rule v target pos good inj rot cycle]
  constructor
  · rintro ⟨E,base,ordinary,old,seed,_,planes⟩
    refine ⟨E,base,?_,planes⟩
    rintro (x|h|⟨g,x⟩)
    · exact ordinary x
    · exact old h
    · exact ((rule g).checks _ _ _ _ _).mp (seed g) x
  · rintro ⟨E,base,pass,planes⟩
    exact ⟨E,base,fun x => pass (.inl x),fun h => pass (.inr (.inl h)),
      fun g => ((rule g).checks _ _ _ _ _).mpr (fun x => pass (.inr (.inr ⟨g,x⟩))),trivial,planes⟩

variable {R : Type} (extra : R → Finset (Ambient F W D))
    (req : (W → ∀ v, L v) → (W → D) → Prop)

def Accepts (s : W ≃+ W) (t : D ≃+ D) (E : Set (Ambient F W D)) :=
  ∀ x k, Exact E (fun y : ↥(extra x) => spin (Prod.map (σ F s) (τ F t)) k y.val)

noncomputable def together := Sum.elim (family F w prev ok T rule v target) extra

theorem compile_tracking (mark : Set (Ambient F W D) → Prop) [Nonempty B] (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (impl : Implements F w req (fun E => Accepts F extra s t E ∧ mark E)) :
    Constrained w s t ok T rule v target pos good req ↔
    ∃ (E : Set (Ambient F W D)) (base : Exact E (offsets (window F w) 0)),
      Accepts F (together F w prev ok T rule v target extra) s t E ∧ mark E ∧
      ∀ i p, ∃ U, good i U ∧ Respects (fun z => entry base (pos i z,p)) U := by
  rw [compiler_with F w s t prev ok T rule v target pos good _ _ inj rot cycle impl]
  constructor
  · rintro ⟨E,base,ordinary,old,seed,⟨more,m⟩,planes⟩
    refine ⟨E,base,?_,m,planes⟩
    rintro ((x|h|⟨g,x⟩)|r)
    · exact ordinary x
    · exact old h
    · exact ((rule g).checks _ _ _ _ _).mp (seed g) x
    · exact more r
  · rintro ⟨E,base,pass,m,planes⟩
    have old : Solves F w prev ok T rule v target E := fun x => pass (.inl x)
    exact ⟨E,base,fun x => old (.inl x),fun h => old (.inr (.inl h)),
      fun g => ((rule g).checks _ _ _ _ _).mpr (fun x => old (.inr (.inr ⟨g,x⟩))),
      ⟨fun r => pass (.inr r),m⟩,planes⟩

end Copies
end QuarterTurns
