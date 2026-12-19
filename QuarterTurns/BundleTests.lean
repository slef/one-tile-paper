import QuarterTurns.Bundle

/-! Simultaneous ordinary constraints on one ambient set E. The tests
are independent of both the symbols and the other output functions. -/
namespace QuarterTurns.Bundle
open Function Channel Lift
variable {ι W D B : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (J i))
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [Fintype D] [Fintype B] (w : B → W) (s : W ≃+ W) (t : D ≃+ D)
    (prev : ι → ι) (ok : (∀ i, J i) → Prop)

abbrev Ambient (W D : Type) := Inputs F W × Outputs F D

def ActiveTests (E : Set (Ambient F W D)) :=
  ∀ i j, Monitor.Pass (window F w) (addPort F W i) (port F D i)
    (σ F s) (τ F t) E ((F i).tests j)

def ReadTests (E : Set (Ambient F W D)) :=
  ∀ i, ShiftFamily.Pass (window F w) (σ F s) (τ F t)
    (ShiftFamily.ignore (tone F D i) (keep F W i)) E

def Exclusions (E : Set (Ambient F W D)) :=
  ∀ tag, ¬ok tag → ShiftFamily.Pass (window F w) (σ F s) (τ F t)
    (ShiftFamily.exclude (tones F D) prev (pick F) tag) E

def Pass (E : Set (Ambient F W D)) :=
  ActiveTests F w s t E ∧ ReadTests F w s t E ∧ Exclusions F w s t prev ok E

variable {w s t} {E : Set (Ambient F W D)}
    (base : Exact E (offsets (window F w) 0)) (inj : Injective w) (rot : ShiftFamily.Stable w s)

abbrev Colors := ∀ i, (F i).Key → (F i).Tone

def Reads (c : W → Colors F) :=
  ∀ z i, tone F D i (output base z) = c z.1 i (z.2 i).2

include inj rot in
theorem read_iff (base : Exact E (offsets (window F w) 0)) :
    ReadTests F w s t E ↔ ∃ c, Reads F base c := by
  have eq (i) := ShiftFamily.reads (τ := τ F t) (tone F D i) (keep F W i) base
    (window_inj F inj) (stable F rot) (tone_onto F i)
    (fun p => (F i).tones.map_eq_zero_iff)
    (fun g h => Prod.ext (by
      change s g.1 = 0
      rw [show g.1 = 0 from congrArg Prod.fst h,map_zero]) (by
      change (F i).keys (g.2 i).2 = 0
      rw [show (g.2 i).2 = 0 from congrArg Prod.snd h,map_zero]))
  constructor
  · intro test
    refine ⟨fun a i k => tone F D i (output base ((a,0) + addPort F W i (0,k))),?_⟩
    intro z i
    apply (eq i).mp (test i)
    change (z.1,(z.2 i).2) = (z.1+0,((0 : Ports F) i +
      Pi.single (M := fun j => (F j).Port) i (0,(z.2 i).2) i).2)
    simp
  · rintro ⟨c,h⟩ i
    apply (eq i).mpr
    intro x y he
    obtain ⟨hx,hy⟩ := Prod.mk.inj (show (x.1,(x.2 i).2) = (y.1,(y.2 i).2) from he)
    rw [h,h,hx,
      hy]

include inj in
theorem live (base : Exact E (offsets (window F w) 0)) (pass : ActiveTests F w s t E)
    {c : W → Colors F} (read : Reads F base c) (a : W) (i : ι) :
    ∃ j, Symbol.Uses (c a i) j := by
  let f := Monitor.localView (addPort F W i) (port F D i) (output base) (a,0)
  have plain := fun j => Monitor.decode base (port_onto F i) (split F inj i) (pass i j) (a,0)
  obtain ⟨b,_,h⟩ := Ordinary.decode_plain (K := (F i).Digit) (E := direct f)
    (F i).a (F i).b plain
  have eq : (fun k => (output b (0,k)).1) = c a i := by
    funext k
    rw [show output b (0,k) = f (0,k) from direct_read f _]
    change tone F D i (output base ((a,0) + addPort F W i (0,k))) = _
    rw [read]
    change c (a+0) i (((0 : Ports F) i + Pi.single (M := fun j => (F j).Port) i (0,k) i).2) = _
    simp
  rwa [eq] at h

variable [Nonempty ι] (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)

include inj rot cycle in
theorem forbid (base : Exact E (offsets (window F w) 0))
    {c : W → Colors F} (read : Reads F base c) :
    Exclusions F w s t prev ok E ↔
      ∀ a tag, (∀ i, Symbol.Uses (c a i) (tag i)) → ok tag := by
  apply ShiftFamily.allowed (tones F D) prev (pick F) (fun i => (F i).tones)
    (fun i => (F i).coord) (fun _ _ => rfl) _ base (window_inj F inj)
    (stable F rot) (tones_onto F) cycle (inputs F W) (fun _ => rfl) c read ok
  intro k
  refine Prod.ext (map_zero s) (funext fun i => Prod.ext ?_ rfl)
  exact map_zero ((F i).tones.trans (AddEquiv.neg _))

include inj rot cycle in
/-- In a passing cover, every selection of active labels works.
This includes the case where equality constraints force singletons. -/
theorem decode (base : Exact E (offsets (window F w) 0)) (pass : Pass F w s t prev ok E) :
    ∃ c, Reads F base c ∧ (∀ a i, ∃ l, Symbol.Uses (c a i) l) ∧
      ∀ a tag, (∀ i, Symbol.Uses (c a i) (tag i)) → ok tag := by
  obtain ⟨c,hc⟩ := (read_iff F inj rot base).mp pass.2.1
  exact ⟨c,hc,live F inj base pass.1 hc,(forbid F prev ok inj rot cycle base hc).mp pass.2.2⟩

omit [Nonempty ι] in
include rot in
theorem active (base : Exact E (offsets (window F w) 0))
    (symbols : W → ∀ i, J i)
    (read : ∀ z i, port F D i (output base z) = (F i).response (symbols z.1 i) (z.2 i)) :
    ActiveTests F w s t E := by
  intro i j
  apply Monitor.realize (compatible F rot i) base (port_onto F i)
  intro z k
  have eq : Monitor.localView (addPort F W i) (port F D i) (output base) z =
      fun x => (F i).response (symbols z.1 i) (z.2 i + x) := by
    funext x
    rw [Monitor.localView,read]
    change (F i).response (symbols (z.1+0) i)
      (z.2 i + Pi.single (M := fun j => (F j).Port) i x i) = _
    simp
  rw [eq]
  exact Monitor.shift_view _ _ _ ((F i).correct (symbols z.1 i) j k)

include inj rot cycle in
theorem realize (base : Exact E (offsets (window F w) 0))
    (symbols : W → ∀ i, J i) (valid : ∀ a, ok (symbols a))
    (read : ∀ z i, port F D i (output base z) = (F i).response (symbols z.1 i) (z.2 i)) :
    Pass F w s t prev ok E := by
  let c : W → Colors F := fun a i k => ((F i).response (symbols a i) (0,k)).1
  have hc : Reads F base c := fun z i => by have h := congrArg Prod.fst (read z i); exact h
  refine ⟨active F rot base symbols read,(read_iff F inj rot base).mpr ⟨c,hc⟩,
    (forbid F prev ok inj rot cycle base hc).mpr ?_⟩
  intro a tag all
  have eq : tag = symbols a := funext (fun i => ((F i).label_iff _ _).mp (all i))
  exact eq.symm ▸ valid a

end QuarterTurns.Bundle
