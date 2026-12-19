import QuarterTurns.Triples
import QuarterTurns.PositionTests

/-! The two-seed test used to detect short runs. Only one fixed choice
of companion digits is needed to decode a run. In the forward direction
the actual seed outputs work for every clock, phase and companion value. -/
namespace QuarterTurns.Probe
open Read PositionSeed QuarterTurns.Frame Position
variable {q : ℕ} {S T : ℤ → Prop} {K L A B : Type}

def record (S : ℤ → Prop) (f : ℤ → ZMod q → K → A) (g : ℤ → ZMod q → L → B)
    (k : K) (l : L) (z : Cell) :=
  (S z.1,f z.1 z.2 k,g z.1 z.2 l)

structure Valid (S : ℤ → Prop) (f : ℤ → ZMod q → K → A) (g : ℤ → ZMod q → L → B) : Prop where
  live : ∀ x, (∃ i, Active (f x i)) ∧ (∃ j, Active (g x j))
  exclude : ∀ x, S x → ∀ i, ¬ (Active (f x i) ∧ Active (g x i))
  planes : ∀ k l, ∃ U, Respects (record S f g k l) U

def Test (q : ℕ) (S : ℤ → Prop) :=
  ∃ (K L A B : Type) (f : ℤ → ZMod q → K → A) (g : ℤ → ZMod q → L → B), Valid S f g

theorem Valid.runs {f : ℤ → ZMod q → K → A} {g : ℤ → ZMod q → L → B}
    (h : Valid S f g) (hq : ¬ 3 ∣ q) : Order.Runs S := by
  intro x hx
  obtain ⟨⟨i,hi⟩,j,hj⟩ := h.live x
  have diff : f x i ≠ f x j := fun e => h.exclude x hx j ⟨e ▸ hi,hj⟩
  obtain ⟨k,hk⟩ := Function.ne_iff.mp diff
  obtain ⟨l,_,_⟩ := hj
  obtain ⟨U,hu⟩ := h.planes k l
  refine Runs.selected_triple _ hu x q hq ?_ ?_ S ?_ hx
  · intro y
    simp [record]
  · obtain ⟨s,hs⟩ := ZMod.intCast_surjective i
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective j
    refine ⟨s,t,fun eq => hk ?_⟩
    simpa only [record,hs,ht] using congrArg (fun w => w.2.1) eq
  · intro i j i' j' e
    exact Iff.of_eq (congrArg Prod.fst e)

theorem Test.runs (h : Test q S) (hq : ¬ 3 ∣ q) : Order.Runs S := by
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  exact h.runs hq

variable {a b c d r s : ℕ} [Fact a.Prime] [Fact b.Prime] [Fact c.Prime] [Fact d.Prime]
    (F : PairData q r s a b c d)

open scoped Classical in
noncomputable def recipe (S : ℤ → Prop) (x : ℤ) : Recipe q (ZMod a) (ZMod c) :=
  if S x then F.choices.separate else Recipe.plain _ _ _

noncomputable def first (S : ℤ → Prop) (t : ZMod c) (y : Digit r) (phase : ZMod q)
    (x : ℤ) (i : ZMod q) (k : Digit r) :=
  let E := recipe F S x
  useful (E.L t) E.src F.P (i+phase) k y

noncomputable def second (S : ℤ → Prop) (u : ZMod a) (z : Digit s) (phase : ZMod q)
    (x : ℤ) (i : ZMod q) (l : Digit s) :=
  let E := recipe F S x
  useful (E.R u) E.src F.Q (i+phase) l z

theorem build (h : Triples.Layout S T)
    (t : ZMod c) (u : ZMod a) (y : Digit r) (z : Digit s) (phase : ZMod q) :
    Valid S (first F S t y phase) (second F S u z phase) := by
  classical
  have act (x : ℤ) (i : ZMod q) := (recipe F S x).activity F.P F.Q (i+phase) u t y z
  constructor
  · intro x
    have both : (∃ v, (recipe F S x).firstLive v) ∧ (∃ v, (recipe F S x).secondLive v) := by
      unfold recipe
      split
      · exact F.choices.both
      · exact ⟨⟨0,rfl⟩,0,rfl⟩
    obtain ⟨⟨i,hi⟩,j,hj⟩ := both
    exact ⟨⟨i-phase,(act _ _).1.mpr (by simpa using hi)⟩,
      j-phase,(act _ _).2.mpr (by simpa using hj)⟩
  · rintro x hx i ⟨l,r⟩
    apply F.choices.disjoint (i+phase)
    simpa only [recipe,hx,ite_true] using And.intro ((act x i).1.mp l) ((act x i).2.mp r)
  · intro k l
    refine ⟨_,h.respects _ ?_ ?_⟩
    · intro x u' j hx hu
      have ex : recipe F S x = recipe F S u' := by simp [recipe,hx,hu]
      simp only [record,first,second,hx,hu]
      rw [ex]
    · intro x i j hx
      have ex : recipe F S x = Recipe.plain _ _ _ := by simp [recipe,hx]
      simp only [record,first,second]
      rw [ex]
      rfl

include F in
theorem test (h : Triples.Layout S T) : Test q S :=
  ⟨_,_,_,_,_,_,build F h 0 0 0 0 0⟩

end QuarterTurns.Probe
