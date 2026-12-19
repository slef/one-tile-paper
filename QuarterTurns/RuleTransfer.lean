import QuarterTurns.BundleSlice
import QuarterTurns.SeedRule

/-! Transfer a seed activity condition through the addition and removal
of the ordinary channels. The same slice works for every rule. -/
namespace QuarterTurns.Bundle.Rule
open Function Channel Lift Extension
variable {ι W D B : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (J i)) {s : W ≃+ W} {t : D ≃+ D}
    (R : Rule s t) (i : ι) (j : J i)
    {w : B → W} {S : Set (W × D)} {E : Set (Ambient F W D)}

/-- Whenever the specified symbol occurs, the observed seed is
constant on the designated line. The symbol itself ignores that line. -/
def Condition {Y : Type} (base : Exact S (offsets w 0)) (label : W → Y) (target : Y) :=
  ∀ x, (∀ l, label (x - R.dir l) = label x) ∧
    (label x = target → ¬ Frame.Active (fun l => R.observe (output base (x - R.dir l))))

variable [DecidableEq ι] [∀ i, DecidableEq (J i)] [Fintype B] [Fintype D]
    [Fintype ι] [∀ i, Fintype (J i)] (inj : Injective w) (rot : ShiftFamily.Stable w s)

def Tests (w : B → W) (E : Set (Ambient F W D)) :=
  R.IgnoreSeed F w E ∧ R.IgnoreDirection F i w E ∧ R.Exclude F i j w E

include inj rot in
theorem recover (base : Exact E (offsets (window F w) 0))
    {c : W → Colors F} (read : Reads F base c) (label : W → J i)
    (spec : ∀ x l, Symbol.Uses (c x i) l ↔ l = label x)
    (h : R.Tests F i j w E) (p : Ports F) :
    R.Condition (project F base p) label j := by
  have hs := (R.seed_iff F inj rot base).mp h.1
  have hd := (R.ignore_iff F i inj rot base).mp h.2.1
  have he := (R.exclude_iff F i j inj rot base read h.1 h.2.1).mp h.2.2
  intro x
  constructor
  · intro l
    have eq : c (x-R.dir l) i = c x i := by
      funext k
      let q : Ports F := Pi.single i (0,k)
      have e : q i = (0,k) := Pi.single_eq_same i _
      have a := hd x q l
      rw [read,read] at a
      simpa only [e] using a
    have hh := (spec (x-R.dir l) _).mpr rfl
    rw [eq] at hh
    exact (spec x _).mp hh
  · intro hit
    have eq (z : W) : R.observe (output (project F base p) z) = R.seed F (output base (z,0)) := by
      have e := congrArg Prod.snd (projected F base p z)
      exact (congrArg R.observe e).trans (hs z p)
    simp_rw [eq]
    exact he x ((spec x _).mpr hit.symm)

include inj rot in
theorem supply (base : Exact S (offsets w 0)) (a : W → ∀ i, J i)
    (h : R.Condition base (fun x => a (origin base x) i) j) :
    R.Tests F i j w (attach S (replies F a)) := by
  let b := Bundle.basic F base (replies F a)
  let c : W → Colors F := fun x u k => Ordinary.colour (F u).slots (a (origin base x) u) k
  have hc : Reads F b c := by
    intro z u
    rw [Bundle.read]
    rfl
  have eq (x : W) (p : Ports F) : R.seed F (output b (x,p)) = R.observe (output base x) := by
    rw [Bundle.read]
    rfl
  have hs : R.IgnoreSeed F w (attach S (replies F a)) := by
    apply (R.seed_iff F inj rot b).mpr
    intro x p
    rw [eq,eq]
  have hd : R.IgnoreDirection F i w (attach S (replies F a)) := by
    apply (R.ignore_iff F i inj rot b).mpr
    intro x p l
    rw [hc,hc]
    simp only [c,(h x).1 l]
  refine ⟨hs,hd,(R.exclude_iff F i j inj rot b hc hs hd).mpr ?_⟩
  intro x use
  have hit : j = a (origin base x) i := ((F i).label_iff _ _).mp use
  simp only [activity,eq]
  exact (h x).2 hit.symm

end QuarterTurns.Bundle.Rule
