import QuarterTurns.BundleFamily
import QuarterTurns.Separation

/-! Synchronize copies and choose a single input tuple that reads the
whole assignment at every background point. -/
namespace QuarterTurns.Copies
open Function Channel Lift Bundle
variable {V R W D B : Type} {L : V → Type}

abbrev Idx (V R : Type) := V × R × R
abbrev Alphabet (L : V → Type) (R : Type) (i : Idx V R) := L i.1

def duplicate (R : Type) (a : ∀ v, L v) (i : Idx V R) : Alphabet L R i := a i.1

def legal (ok : (∀ v, L v) → Prop) (t : ∀ i, Alphabet L R i) :=
  ∃ a, ok a ∧ t = duplicate R a

theorem sync [Nontrivial R] (ok : (∀ v, L v) → Prop)
    (live : ∀ i, Alphabet L R i → Prop)
    (exists_label : ∀ i, ∃ l, live i l) (all : ∀ t, (∀ i, live i (t i)) → legal ok t) :
    ∃ a, ok a ∧ ∀ i l, live i l ↔ l = a i.1 := by
  classical
  choose t ht using exists_label
  obtain ⟨a,ha,rfl⟩ := all t ht
  refine ⟨a,ha,fun i l => ⟨fun hl => ?_,fun eq => eq.symm ▸ ht i⟩⟩
  let u := update (duplicate R a) i l
  have hu (j) : live j (u j) := by
    by_cases h : j = i
    · subst j; simpa [u] using hl
    · simpa [u,h] using ht j
  obtain ⟨b,_,h⟩ := all u hu
  obtain ⟨x,hx⟩ := exists_ne i.2.1
  let j : Idx V R := (i.1,x,i.2.2)
  have ne : j ≠ i := fun e => hx (congrArg (fun y => y.2.1) e)
  have e : l = b i.1 := by simpa [u,duplicate] using congrFun h i
  have d : a i.1 = b i.1 := by simpa [u,ne,duplicate] using congrFun h j
  exact e.trans d.symm

variable [AddCommGroup W] [AddCommGroup D] [Nontrivial W]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] [Fintype B] [Fintype D]
    (F : ∀ i, Ordinary.Data (Alphabet L W i))
    {w : B → W} {s : W ≃+ W} {t : D ≃+ D} (prev : Idx V W → Idx V W)
    (ok : (∀ v, L v) → Prop) (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    {E : Set (Ambient F W D)}

include inj rot cycle in
theorem separate (base : Exact E (offsets (window F w) 0))
    (h : Pass F w s t prev (legal ok) E) :
    ∃ (a : W → ∀ v, L v) (p : Ports F) (c : W → Colors F), (∀ x, ok (a x)) ∧
      Reads F base c ∧ (∀ x i l, Symbol.Uses (c x i) l ↔ l = a x i.1) ∧
      ∀ x y, output base (x,p) = output base (y,p) → a x = a y := by
  obtain ⟨c,read,live,all⟩ := decode F prev (legal ok) inj rot cycle base h
  choose a ha spec using (fun x => sync ok (fun i => Symbol.Uses (c x i)) (live x) (all x))
  have hs := Symbol.simultaneous (D := fun v i => (F (v,i)).Digit)
    (Y := fun v i => (F (v,i)).Tone) a
    (fun v i x => c x (v,i)) (fun v i x => spec x (v,i))
  obtain ⟨k,hk⟩ := hs
  let p : Ports F := fun i => (0,k i.1 i.2)
  refine ⟨a,p,c,ha,read,spec,fun x y eq => hk x y ?_⟩
  funext v i
  exact (read (x,p) (v,i)).symm.trans
    ((congrArg (tone F D (v,i)) eq).trans (read (y,p) (v,i)))

end QuarterTurns.Copies
