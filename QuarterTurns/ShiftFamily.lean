import QuarterTurns.MonitorTurns

/-! A family of input shifts indexed by visible outputs. Closure under
conjugation gives all four rotated equations, including translated
windows and arbitrary changes in the remaining outputs. -/
namespace QuarterTurns.ShiftFamily
open Function Channel Lift Orbit
open scoped Classical
variable {G P Q B I : Type} [AddCommGroup G] [AddCommGroup P] [AddCommGroup Q]
    {w : B → G} {E : Set (G × P)} (base : Exact E (offsets w 0))

theorem project (π : P →+ Q) (onto : Surjective π) (f : Q → G) :
    Exact E (offsets w (f ∘ π)) ↔
      Exact (direct (π ∘ output base)) (offsets (fun _ : Unit => 0) f) := by
  let r := fun q => (f q,q)
  let e : P ≃ Monitor.Fiber π r :=
    { toFun := fun p => ⟨(π p,p),rfl⟩
      invFun := fun t => t.val.2
      left_inv := fun _ => rfl
      right_inv := fun t => Subtype.ext (Prod.ext t.property rfl) }
  rw [Channel.equation base,Channel.equation (direct_exact _)]
  apply forall_congr'
  intro z
  simp only [direct_read,comp_apply]
  rw [← Monitor.cancel π r onto (fun q => output base (z - f q))]
  exact e.bijective.of_comp_iff (fun u => u.val.2 + output base (z - f u.val.1))

variable (w) (σ : G ≃+ G) (τ : P ≃+ P) (f : I → P → G)

def Closed : Prop :=
  ∀ i, ∃ j, ∀ p, σ (f i p) = f j (τ p)

def Stable : Prop :=
  ∃ v, ∃ e : Equiv.Perm B, ∀ b, σ (w b) = w (e b) + v

theorem turns (stable : Stable w σ) (closed : Closed σ τ f)
    (pass : ∀ i, Exact E (offsets w (f i))) :
    ∀ i k, Exact E (spin (Prod.map σ τ) k ∘ offsets w (f i)) := by
  obtain ⟨v,e,he⟩ := stable
  have more (a : G × P ≃+ G × P)
      (h : ∀ i, Exact E (a ∘ offsets w (f i))) (i) :
      Exact E (a ∘ Prod.map σ τ ∘ offsets w (f i)) := by
    obtain ⟨j,hj⟩ := closed i
    apply PositionSeed.translate_test (e.prodCongr τ.toEquiv) (a (v,0)) _ (h j)
    rintro ⟨b,p⟩
    simp only [comp_apply,← map_add]
    simp [offsets,he,hj,add_right_comm]
  let a := σ.prodCongr τ
  have h := more (AddEquiv.refl _) pass
  have hh := more a h
  have hhh := more (a.trans a) hh
  intro i k
  fin_cases k
  · exact pass i
  · exact h i
  · exact hh i
  · exact hhh i

variable [Fintype B] [Fintype P]
noncomputable def test (i : I) := Ordinary.imageOf (offsets w (f i))

def Pass (E : Set (G × P)) :=
  ∀ i k, Exact E (fun t : ↥(test w f i) => spin (Prod.map σ τ) k t.val)

theorem iff_plain (inj : Injective w) (stable : Stable w σ) (closed : Closed σ τ f) :
    Pass w σ τ f E ↔ ∀ i, Exact E (offsets w (f i)) := by
  constructor
  · exact fun h i => Ordinary.of_image (Channel.injective inj _) (h i 0)
  · intro h i k
    exact PositionSeed.finite_test _ (offsets w (f i)) _ (turns w σ τ f stable closed h i k)

variable {w σ τ} {U : Type} [AddCommGroup U]
    (π : P →+ Q) (keep : G →+ U)

noncomputable def ignore (g : ↥keep.ker) (p : P) := shift g.val (π p)

omit [Fintype B] [Fintype P] in
theorem ignore_closed (out : ∀ p, π (τ p) = 0 ↔ π p = 0)
    (inp : ∀ g, keep g = 0 → keep (σ g) = 0) : Closed σ τ (ignore π keep) := by
  intro g
  refine ⟨⟨σ g.val,inp _ g.property⟩,fun p => ?_⟩
  by_cases e : π p = 0 <;> simp [ignore,shift,out,e]

theorem reads (base : Exact E (offsets w 0)) (inj : Injective w) (stable : Stable w σ)
    (onto : Surjective π) (out : ∀ p, π (τ p) = 0 ↔ π p = 0)
    (inp : ∀ g, keep g = 0 → keep (σ g) = 0) :
    Pass w σ τ (ignore π keep) E ↔
      ∀ x y, keep x = keep y → π (output base x) = π (output base y) := by
  rw [iff_plain _ _ _ _ inj stable (ignore_closed π keep out inp)]
  have eq (g : ↥keep.ker) : Exact E (offsets w (ignore π keep g)) ↔
      ∀ z, π (output base (z-g.val)) = π (output base z) := by
    rw [show ignore π keep g = (shift g.val ∘ π) from rfl,project base π onto,
      invariance (direct_exact _)]
    simp only [direct_read,comp_apply]
  simp_rw [eq]
  constructor
  · intro h x y he
    have hg : keep (y-x) = 0 := by rw [map_sub,he,sub_self]
    simpa using h ⟨y-x,hg⟩ y
  · intro h g z
    apply h
    rw [map_sub,show keep g.val = 0 from g.property,sub_zero]

end QuarterTurns.ShiftFamily
