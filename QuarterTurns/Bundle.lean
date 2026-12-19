import QuarterTurns.OrdinaryData

/-! A family of ordinary channels attached to a common background.
The background carries the windows and may have its own outputs. -/
namespace QuarterTurns.Bundle
open Function Ordinary Channel Lift
variable {ι W D B : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (J i))

abbrev Ports := ∀ i, (F i).Port
abbrev Keys := ∀ i, (F i).Key
abbrev Tones := ∀ i, (F i).Tone
abbrev Inputs (W : Type) := W × Ports F
abbrev Outputs (D : Type) := D × Ports F

def window (w : B → W) (b : B) : Inputs F W := (w b,0)

def σ (s : W ≃+ W) : Inputs F W ≃+ Inputs F W :=
  s.prodCongr (AddEquiv.piCongrRight (fun i => (F i).input))

def τ (t : D ≃+ D) : Outputs F D ≃+ Outputs F D :=
  t.prodCongr (AddEquiv.piCongrRight (fun i => (F i).outputTurn))

def port (D : Type) [AddCommGroup D] (i : ι) : Outputs F D →+ (F i).Port where
  toFun p := p.2 i
  map_zero' := rfl
  map_add' _ _ := rfl

def tones (D : Type) [AddCommGroup D] : Outputs F D →+ Tones F where
  toFun p i := (p.2 i).1
  map_zero' := rfl
  map_add' _ _ := rfl

def inputs (W : Type) [AddCommGroup W] : Inputs F W →+ W × Keys F where
  toFun z := (z.1,fun i => (z.2 i).2)
  map_zero' := rfl
  map_add' _ _ := rfl

def pick (z : W × Keys F) : Inputs F W := (z.1,fun i => (0,z.2 i))

def keep (W : Type) [AddCommGroup W] (i : ι) : Inputs F W →+ W × (F i).Key where
  toFun z := (z.1,(z.2 i).2)
  map_zero' := rfl
  map_add' _ _ := rfl

def tone (D : Type) [AddCommGroup D] (i : ι) : Outputs F D →+ (F i).Tone :=
  (AddMonoidHom.fst _ _).comp (port F D i)

theorem tones_onto : Surjective (tones F D) :=
  fun p => ⟨(0,fun i => (p i,0)),rfl⟩

variable [DecidableEq ι]

def addPort (W : Type) [AddCommGroup W] (i : ι) : (F i).Port →+ Inputs F W :=
  (0 : (F i).Port →+ W).prod (AddMonoidHom.single (fun j => (F j).Port) i)

theorem port_onto (i : ι) : Surjective (port F D i) :=
  fun p => ⟨(0,Pi.single (M := fun j => (F j).Port) i p),Pi.single_eq_same (M := fun j => (F j).Port) i p⟩

theorem tone_onto (i : ι) : Surjective (tone F D i) := by
  intro p
  obtain ⟨z,h⟩ := port_onto (D := D) F i (p,0)
  exact ⟨z,congrArg Prod.fst h⟩

variable {w : B → W} {s : W ≃+ W} {t : D ≃+ D}

omit [DecidableEq ι] [AddCommGroup W] in
theorem window_inj (inj : Injective w) : Injective (window F w) :=
  fun _ _ e => inj (congrArg Prod.fst e)

omit [DecidableEq ι] in
theorem stable (rot : ShiftFamily.Stable w s) : ShiftFamily.Stable (window F w) (σ F s) := by
  obtain ⟨v,e,h⟩ := rot
  refine ⟨(v,0),e,fun b => Prod.ext (h b) ?_⟩
  exact (map_zero (AddEquiv.piCongrRight (fun i => (F i).input))).trans (zero_add _).symm

theorem split (inj : Injective w) (i : ι) :
    Injective (fun p : B × (F i).Port => window F w p.1 + addPort F W i p.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  change (w a + 0,0 + Pi.single (M := fun j => (F j).Port) i x) =
    (w b + 0,0 + Pi.single (M := fun j => (F j).Port) i y) at h
  simp only [add_zero,zero_add,Prod.mk.injEq] at h
  exact Prod.ext (inj h.1) (by simpa using congrFun h.2 i)

theorem compatible (rot : ShiftFamily.Stable w s) (i : ι) :
    Monitor.Compatible (window F w) (addPort F W i) (port F D i) (σ F s) (τ F t)
      (turn (F i).x (F i).y (F i).keys) := by
  refine ⟨stable F rot,?_,?_⟩
  · intro p
    rw [Data.diagonal]
    apply Prod.ext (map_zero s)
    funext j
    change (F j).input (Pi.single (M := fun a => (F a).Port) i p.1 j) =
      Pi.single (M := fun a => (F a).Port) i ((F i).input p.1) j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  · intro p z
    rw [Data.diagonal]
    exact (F i).outputTurn.injective.eq_iff.symm

end QuarterTurns.Bundle
