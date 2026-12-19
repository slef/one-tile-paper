import QuarterTurns.BundleTests

/-! Adding inputs and freely offset outputs preserves old tests.
Conversely, an arbitrary solution of the extended tests projects to
a solution on every slice of the new inputs. -/
namespace QuarterTurns.Extension
open Function Lift Orbit
variable {W D U V T : Type}
    [AddCommGroup W] [AddCommGroup D] [AddCommGroup U] [AddCommGroup V]
    (S : Set (W × D)) (f : W → U → V) (r : T → W × D)

def attach : Set ((W × U) × D × V) :=
  {z | (z.1.1,z.2.1) ∈ S ∧ z.2.2 = f z.1.1 z.1.2}

def pad (r : T → W × D) (x : T × V) : (W × U) × D × V :=
  (((r x.1).1,0),(r x.1).2,x.2)

variable {E : Set ((W × U) × D × V)}

def slice (E : Set ((W × U) × D × V)) (u : U) : Set (W × D) :=
  {z | ∃ v, ((z.1,u),z.2,v) ∈ E}

theorem extend (h : Exact S r) : Exact (attach S f) (pad r) := by
  rintro ⟨⟨w,u⟩,d,v⟩
  obtain ⟨i,hi,hu⟩ := h (w,d)
  refine ⟨(i,v-f (w-(r i).1) u),?_,?_⟩
  · exact ⟨hi,by simp [pad]⟩
  · rintro ⟨j,b⟩ hj
    obtain rfl := hu j hj.1
    have eq : v - b = f (w - (r j).1) u := by simpa [pad] using hj.2
    exact Prod.ext rfl (by rw [← eq,sub_sub_cancel])

theorem restrict (h : Exact E (pad r)) (u : U) : Exact (slice E u) r := by
  rintro ⟨w,d⟩
  obtain ⟨⟨i,v⟩,hi,hu⟩ := h ((w,u),d,0)
  refine ⟨i,⟨-v,by simpa [pad] using hi⟩,?_⟩
  rintro j ⟨y,hy⟩
  exact (Prod.mk.inj (hu (j,-y) (by simpa [pad] using hy))).1

variable (s : W ≃+ W) (t : D ≃+ D) (a : U ≃+ U) (b : V ≃+ V)

def rotate := Prod.map (s.prodCongr a) (t.prodCongr b)

theorem spin_pad (k : Fin 4) (x : T × V) :
    spin (rotate s t a b) k (pad r x) =
      pad (spin (Prod.map s t) k ∘ r) (x.1,Ordinary.power b k x.2) := by
  have one (w : W) (d : D) (v : V) :
      rotate s t a b ((w,0),d,v) = ((s w,0),t d,b v) :=
    Prod.ext (Prod.ext rfl (map_zero a)) rfl
  fin_cases k <;> simp [spin,pad,one,Ordinary.power]

theorem turns (k : Fin 4) :
    Exact E (spin (rotate s t a b) k ∘ pad r) ↔
      Exact E (pad (spin (Prod.map s t) k ∘ r)) := by
  unfold Lift.Exact
  apply forall_congr'
  intro z
  apply ((Equiv.refl T).prodCongr (Ordinary.power b k).toEquiv).existsUnique_congr
  intro x
  simp only [comp_apply,spin_pad]
  rfl

open scoped Classical
variable [Fintype V] (L : Finset (W × D))

noncomputable def test (U V : Type) [AddCommGroup U] [Fintype V] :=
  Ordinary.imageOf (pad (U := U) (V := V) (fun x : ↥L => x.val))

omit [AddCommGroup W] [AddCommGroup D] [AddCommGroup V] in
theorem nonempty [Nonempty V] (h : L.Nonempty) : (test L U V).Nonempty := by
  have : Nonempty ↥L := h.to_subtype
  exact Ordinary.imageOf_nonempty _

omit [Fintype V] [AddCommGroup W] [AddCommGroup D] [AddCommGroup V] in
theorem pad_inj (inj : Injective r) : Injective (pad (U := U) (V := V) r) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have eq := Prod.mk.inj h
  exact Prod.ext (inj (Prod.ext (Prod.mk.inj eq.1).1 (Prod.mk.inj eq.2).1))
    (Prod.mk.inj eq.2).2

def checks (E : Set ((W × U) × D × V)) :=
  ∀ k, Exact E (fun x : ↥(test L U V) => spin (rotate s t a b) k x.val)

theorem lift_test (h : ∀ k, Exact S (fun x : ↥L => spin (Prod.map s t) k x.val)) :
    checks s t a b L (attach S f) := by
  intro k
  apply PositionSeed.finite_test _ (pad (U := U) (V := V) (fun x : ↥L => x.val))
    (spin (rotate s t a b) k)
  exact (turns _ s t a b k).mpr (extend _ _ _ (h k))

theorem image_exact {G A : Type} [AddCommGroup G] [Fintype A] {H : Set G}
    (r : A → G) (inj : Injective r) (g : G → G)
    (h : Exact H (fun x : ↥(Ordinary.imageOf r) => g x.val)) : Exact H (g ∘ r) := by
  intro z
  let e : A ≃ ↥(Ordinary.imageOf r) := Equiv.ofBijective
    (fun x => (⟨r x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩ : ↥(Ordinary.imageOf r))) (by
      constructor
      · exact fun _ _ he => inj (congrArg Subtype.val he)
      · rintro ⟨y,hy⟩
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨x,rfl⟩)
  exact (e.existsUnique_congr (fun _ => Iff.rfl)).mpr (h z)

theorem project_test (h : checks s t a b L E) (u : U) (k : Fin 4) :
    Exact (slice E u) (fun x : ↥L => spin (Prod.map s t) k x.val) := by
  let r := pad (U := U) (V := V) (fun x : ↥L => x.val)
  have he : Exact E (spin (rotate s t a b) k ∘ r) :=
    image_exact r (pad_inj _ Subtype.val_injective) _ (h k)
  exact restrict _ ((turns _ s t a b k).mp he) u

end QuarterTurns.Extension
