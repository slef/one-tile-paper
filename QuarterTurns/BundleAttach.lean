import QuarterTurns.Extension

/-! Attach the ordinary channels to any solution of the background
basic test. Read the symbol at the record selected by each window. -/
namespace QuarterTurns.Bundle
open Function Channel Lift Extension
variable {ι W D B : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (J i)) {w : B → W} {S : Set (W × D)}
    (base : Exact S (offsets w 0))

noncomputable def extendView (f : W → Ports F → Ports F) (z : Inputs F W) :=
  (output base z.1, f (z.1 - w (record base z.1).1) z.2)

theorem basic (base : Exact S (offsets w 0)) (f : W → Ports F → Ports F) :
    Exact (attach S f) (offsets (window F w) 0) := by
  let e := (Equiv.prodAssoc B D (Ports F)).symm
  have he := Extension.extend (U := Ports F) S f _ base
  intro z
  apply (e.existsUnique_congr _).mpr (he z)
  rintro ⟨b,d,v⟩
  simp [offsets,pad,window,e]

theorem read (base : Exact S (offsets w 0)) (f : W → Ports F → Ports F) (z : Inputs F W) :
    output (basic F base f) z = extendView F base f z := by
  let b := (record base z.1).1
  apply Eq.symm
  apply ((Channel.basic (basic F base f) z b _).mp _).2
  refine ⟨(Channel.basic base z.1 b _).mpr ⟨rfl,rfl⟩,?_⟩
  simp [window,extendView,b]

variable [∀ i, DecidableEq (J i)]
    (symbols : W → ∀ i, J i)

def replies (x : W) (p : Ports F) : Ports F :=
  fun i => (F i).response (symbols x i) (p i)

variable [DecidableEq ι] [Fintype ι] [Nonempty ι] [∀ i, Fintype (J i)]
    [Fintype D] [Fintype B] {s : W ≃+ W} {t : D ≃+ D} (prev : ι → ι)
    (ok : (∀ i, J i) → Prop) (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)

include base inj rot cycle in
theorem attached (valid : ∀ x, ok (symbols x)) :
    Pass F w s t prev ok (attach S (replies F symbols)) := by
  apply realize F prev ok inj rot cycle (basic F base _)
    (fun x => symbols (x - w (record base x).1)) (fun _ => valid _)
  intro z i
  rw [read]
  rfl

end QuarterTurns.Bundle
