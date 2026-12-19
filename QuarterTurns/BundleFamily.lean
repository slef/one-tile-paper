import QuarterTurns.BundleAttach

/-! A finite index type and one nonempty finite set of offsets per
test, including the basic test. No solution is used to define them. -/
namespace QuarterTurns.Bundle
open Function Lift Channel Orbit
open scoped Classical
variable {ι W D B : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (J i)) [DecidableEq ι] [Fintype ι]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [Fintype D] [Fintype B] (w : B → W) (prev : ι → ι) (ok : (∀ i, J i) → Prop)

abbrev Index (W : Type) [AddCommGroup W] :=
  Option ((Σ i, Option (F i).Tone) ⊕ (Σ i, ↥(keep F W i).ker) ⊕
    (Σ t : {t : (∀ i, J i) // ¬ok t}, ∀ i, (F (prev i)).Tone → (F i).Digit (t.val i)))

theorem index_finite [Fintype W] : Finite (Index F prev ok W) := by
  have a : Fintype (Σ i, Option (F i).Tone) := inferInstance
  have b : Fintype (Σ i, ↥(keep F W i).ker) := inferInstance
  have c : Fintype (Σ t : {t : (∀ i, J i) // ¬ok t},
    ∀ i, (F (prev i)).Tone → (F i).Digit (t.val i)) := inferInstance
  unfold Index
  infer_instance

noncomputable def family (D : Type) [AddCommGroup D] [Fintype D] :
    Index F prev ok W → Finset (Ambient F W D)
  | none => Ordinary.imageOf (offsets (window F w) 0)
  | some (.inl ⟨i,j⟩) =>
      Monitor.test (window F w) (addPort F W i) (port F D i) ((F i).tests j)
  | some (.inr (.inl ⟨i,g⟩)) => ShiftFamily.test (window F w)
      (ShiftFamily.ignore (tone F D i) (keep F W i)) g
  | some (.inr (.inr ⟨tag,f⟩)) => ShiftFamily.test (window F w)
      (ShiftFamily.exclude (tones F D) prev (pick F) tag.val) f

theorem nonempty [Nonempty B] (i : Index F prev ok W) : (family F w prev ok D i).Nonempty := by
  rcases i with _|⟨i,j⟩|⟨i,g⟩|⟨tag,f⟩
  · exact Ordinary.imageOf_nonempty _
  · exact Monitor.nonempty _ _ _ (port_onto F i) (Ordinary.nonempty _ _ _)
  · exact Ordinary.imageOf_nonempty _
  · exact Ordinary.imageOf_nonempty _

variable (s : W ≃+ W) (t : D ≃+ D)

def Checks (E : Set (Ambient F W D)) :=
  ∀ i k, Exact E (fun x : ↥(family F w prev ok D i) =>
    spin (Prod.map (σ F s) (τ F t)) k x.val)

theorem checks_iff (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (E : Set (Ambient F W D)) :
    Checks F w prev ok s t E ↔ Exact E (offsets (window F w) 0) ∧ Pass F w s t prev ok E := by
  constructor
  · intro test
    exact ⟨Ordinary.of_image (Channel.injective (window_inj F inj) _) (test none 0),
      fun i j => test (some (.inl ⟨i,j⟩)),
      fun i g => test (some (.inr (.inl ⟨i,g⟩))),
      fun tag bad f => test (some (.inr (.inr ⟨⟨tag,bad⟩,f⟩)))⟩
  · rintro ⟨base,h,read,ex⟩ (_|⟨i,j⟩|⟨i,g⟩|⟨tag,f⟩)
    · have eq := ShiftFamily.iff_plain (window F w) (σ F s) (τ F t)
        (fun _ : Unit => 0) (window_inj F inj) (stable F rot)
        (fun _ => ⟨(),fun p => map_zero (σ F s)⟩) (E := E)
      exact eq.mpr (fun _ => base) ()
    · exact h i j
    · exact read i g
    · exact ex tag.val tag.property f

end QuarterTurns.Bundle
