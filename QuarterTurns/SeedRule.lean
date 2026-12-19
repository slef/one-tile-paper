import QuarterTurns.BundleTests
import QuarterTurns.Gate

/-! Conditional exclusion between one ordinary label and a background
seed. A rule monitors a quotient of the background outputs along a
family of directions closed under the input rotation. -/
namespace QuarterTurns.Bundle
open Function Channel Lift
variable {ι W D B : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (J i)) {s : W ≃+ W} {t : D ≃+ D}

structure Rule (s : W ≃+ W) (t : D ≃+ D) where
  Q : Type
  L : Type
  [add : AddCommGroup Q]
  [finiteQ : Fintype Q]
  [finiteL : Fintype L]
  observe : D →+ Q
  onto : Surjective observe
  rotate : Q ≃+ Q
  out : ∀ d, observe (t d) = rotate (observe d)
  dir : L → W
  next : L → L
  inp : ∀ x, s (dir x) = dir (next x)

attribute [instance] Rule.add Rule.finiteQ Rule.finiteL

namespace Rule
variable (R : Rule s t) (i : ι) (j : J i)

def seed : Outputs F D →+ R.Q := R.observe.comp (AddMonoidHom.fst _ _)
def both := (tone F D i).prod (R.seed F)
def step (l : R.L) : Inputs F W := (R.dir l,0)

variable [DecidableEq ι] [∀ i, DecidableEq (J i)]

def move (k : (F i).Digit j) (l : R.L) : Inputs F W :=
  (R.dir l,Pi.single (M := fun a => (F a).Port) i (0,update (0 : (F i).Key) j k))

omit [DecidableEq ι] [∀ i, DecidableEq (J i)] in
theorem seed_onto : Surjective (R.seed F) := by
  intro q
  obtain ⟨d,rfl⟩ := R.onto q
  exact ⟨(d,0),rfl⟩

omit [∀ i, DecidableEq (J i)] in
theorem both_onto : Surjective (R.both F i) := by
  rintro ⟨a,q⟩
  obtain ⟨d,rfl⟩ := R.onto q
  obtain ⟨p,hp⟩ := tone_onto (D := D) F i a
  exact ⟨(d,p.2),Prod.ext hp rfl⟩

theorem closed : ShiftFamily.Closed (σ F s) (τ F t) (Gate.shifts (R.both F i) (R.move F i j)) := by
  apply Gate.closed _ _ (F i).tones R.rotate ((F i).coord j) R.next
  · intro p
    exact Prod.ext rfl (R.out p.1)
  · intro k l
    refine Prod.ext (R.inp l) ?_
    funext a
    change (F a).input ((R.move F i j k l).2 a) = (R.move F i j _ _).2 a
    by_cases h : a = i
    · subst a
      simp only [move,Pi.single_eq_same]
      refine Prod.ext (map_zero ((F i).tones.trans (AddEquiv.neg _))) ?_
      funext m
      change (F i).coord m (update (0 : (F i).Key) j k m) = _
      by_cases hm : m = j
      · subst m; simp
      · simp [hm]
    · simp [move,Pi.single_eq_of_ne h]

variable [Fintype B] [Fintype D] [Fintype ι] [∀ i, Fintype (J i)] (w : B → W)

def IgnoreSeed (E : Set (Ambient F W D)) :=
  ShiftFamily.Pass (window F w) (σ F s) (τ F t)
    (Gate.lock (R.seed F) (fun p : Ports F => ((0 : W),p))) E

def IgnoreDirection (E : Set (Ambient F W D)) :=
  ShiftFamily.Pass (window F w) (σ F s) (τ F t)
    (Gate.lock (tone F D i) (R.step F)) E

def Exclude (E : Set (Ambient F W D)) :=
  ShiftFamily.Pass (window F w) (σ F s) (τ F t)
    (Gate.shifts (R.both F i) (R.move F i j)) E

variable {w} {E : Set (Ambient F W D)}
    (base : Exact E (offsets (window F w) 0)) (inj : Injective w) (rot : ShiftFamily.Stable w s)

include inj rot in
theorem seed_iff (base : Exact E (offsets (window F w) 0)) :
    R.IgnoreSeed F w E ↔ ∀ x p, R.seed F (output base (x,p)) = R.seed F (output base (x,0)) := by
  unfold IgnoreSeed
  rw [Gate.locked (R.seed F) (fun p : Ports F => ((0 : W),p)) (τ := τ F t) base
    (window_inj F inj) (stable F rot) (R.seed_onto F)
    (fun p => by change R.observe (t p.1) = 0 ↔ R.observe p.1 = 0; rw [R.out,R.rotate.map_eq_zero_iff])
    (fun p => ⟨(σ F s (0,p)).2,Prod.ext (map_zero s) rfl⟩)]
  constructor
  · intro h x p
    simpa using (h (x,p) p).symm
  · rintro h ⟨x,p⟩ y
    simpa using (h x (p-y)).trans (h x p).symm

include inj rot in
theorem ignore_iff (base : Exact E (offsets (window F w) 0)) :
    R.IgnoreDirection F i w E ↔ ∀ x p l,
      tone F D i (output base (x-R.dir l,p)) = tone F D i (output base (x,p)) := by
  unfold IgnoreDirection
  rw [Gate.locked (tone F D i) (R.step F) (τ := τ F t) base (window_inj F inj) (stable F rot) (tone_onto F i)
    (fun _ => (F i).tones.map_eq_zero_iff)
    (fun l => ⟨R.next l,Prod.ext (R.inp l)
      (map_zero (AddEquiv.piCongrRight (fun i => (F i).input)))⟩)]
  simp [Prod.forall,step]

def varied (c : W → Colors F) (z : Inputs F W) (x : (F i).Digit j) :=
  c z.1 i (update (z.2 i).2 j ((z.2 i).2 j - x))

omit [AddCommGroup W] [Fintype B] [Fintype D] [Fintype ι] [∀ i, Fintype (J i)] in
theorem uses (c : W → Colors F) (a : W) :
    Symbol.Uses (c a i) j ↔ ∃ p, Frame.Active (varied F i j c (a,p)) := by
  rw [Symbol.uses_iff]
  constructor
  · rintro ⟨k,x,y,h⟩
    let p : Ports F := Pi.single i (0,k)
    have eq : p i = (0,k) := Pi.single_eq_same i _
    exact ⟨p,k j - x,k j - y,by simpa [varied,eq] using h⟩
  · rintro ⟨p,x,y,h⟩
    exact ⟨(p i).2,(p i).2 j - x,(p i).2 j - y,h⟩

noncomputable def activity (base : Exact E (offsets (window F w) 0)) (x : W) :=
  Frame.Active (fun l => R.seed F (output base (x - R.dir l,0)))

include inj rot in
theorem exclude_iff (base : Exact E (offsets (window F w) 0))
    {c : W → Colors F} (hc : Reads F base c)
    (seedTest : R.IgnoreSeed F w E) (dirTest : R.IgnoreDirection F i w E) :
    R.Exclude F i j w E ↔ ∀ x, Symbol.Uses (c x i) j → ¬ R.activity F base x := by
  have hs := (R.seed_iff F inj rot base).mp seedTest
  have hd := (R.ignore_iff F i inj rot base).mp dirTest
  let d := fun (z : Inputs F W) l => R.seed F (output base (z.1 - R.dir l,0))
  have loc (z : Inputs F W) (x : (F i).Digit j) (l : R.L) :
      R.both F i (output base (z - R.move F i j x l)) = (varied F i j c z x,d z l) := by
    refine Prod.ext ?_ (hs (z.1 - R.dir l) (z.2 - (R.move F i j x l).2))
    have e := (hd z.1 (z.2 - (R.move F i j x l).2) l).trans (hc _ i)
    refine e.trans ?_
    change c z.1 i ((z.2 i).2 - ((R.move F i j x l).2 i).2) = _
    simp only [move,Pi.single_eq_same,digit_sub,varied]
  rw [Exclude,Gate.iff_inactive _ _ base (window_inj F inj) (stable F rot)
    (R.closed F i j) (R.both_onto F i) _ _ loc]
  constructor
  · intro test x use act
    obtain ⟨p,hp⟩ := (uses F i j c x).mp use
    exact test (x,p) ⟨hp,act⟩
  · exact fun h z hz => h z.1 ((uses F i j c z.1).mpr ⟨z.2,hz.1⟩) hz.2

end Rule
end QuarterTurns.Bundle
