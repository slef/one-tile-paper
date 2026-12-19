import QuarterTurns.Symbol
import QuarterTurns.Channel

/-! Exclusion of tuples of ordinary symbols. A digit shift may permute
the selected alphabet differently at each base point. All other private
digits are fixed. The base point ranges over the shared context and
independent private assignments. -/
namespace QuarterTurns
open Function Lift

theorem Symbol.uses_iff {J Y : Type} [DecidableEq J] {K : J → Type}
    (c : ((j : J) → K j) → Y) (j : J) :
    Uses c j ↔ ∃ k, Frame.Active (fun t => c (update k j t)) := by
  constructor
  · rintro ⟨x,y,h,ne⟩
    refine ⟨x,x j,y j,?_⟩
    have e : update x j (y j) = y := by
      funext i
      by_cases hi : i = j
      · subst i; simp
      · exact (update_of_ne hi _ _).trans (h i hi)
    simpa [e] using ne
  · rintro ⟨k,x,y,h⟩
    exact ⟨_,_,fun i hi => (update_of_ne hi x k).trans (update_of_ne hi y k).symm,h⟩

namespace Channel
variable {G B W ι : Type} [AddCommGroup G]
    {J Q : ι → Type} [∀ i, DecidableEq (J i)] [∀ i, AddCommGroup (Q i)]
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (Q i)]
    {D : ∀ i, J i → Type} {E : Set (G × ((i : ι) → Q i))} {w : B → G}
    (base : Exact E (offsets w 0))
    (prev : ι → ι) (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (ctx : G → W) (digits : G → ∀ i j, D i j)
    (onto : Surjective (fun z => (ctx z,digits z)))
    (colour : W → ∀ i, ((j : J i) → D i j) → Q i)

include cycle onto
theorem forbid (tag : ∀ i, J i)
    (move : ((i : ι) → D i (tag i)) → G)
    (vary : G → ∀ i, Equiv.Perm (D i (tag i)))
    (shifted : ∀ z k i, output base (z - move k) i =
      colour (ctx z) i (update (digits z i) (tag i) (vary z i (k i)))) :
    (∀ f : ∀ i, Q (prev i) → D i (tag i),
      Exact E (offsets w (fun e => move (fun i => f i (e (prev i)))))) ↔
      ∀ a, ¬∀ i, Symbol.Uses (colour a i) (tag i) := by
  classical
  rw [exclusion base prev cycle move
    (fun z i t => colour (ctx z) i (update (digits z i) (tag i) (vary z i t))) shifted]
  constructor
  · intro no a all
    choose k hk using (fun i => (Symbol.uses_iff _ _).mp (all i))
    obtain ⟨z,hz⟩ := onto (a,k)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    apply no z
    intro i
    obtain ⟨u,v,ne⟩ := hk i
    exact ⟨(vary z i).symm u,(vary z i).symm v,by simpa using ne⟩
  · intro no z all
    apply no (ctx z)
    intro i
    obtain ⟨u,v,ne⟩ := all i
    exact (Symbol.uses_iff _ _).mpr ⟨digits z i,vary z i u,vary z i v,ne⟩

/-- Test exactly the forbidden tuples, using one family of shifts per tuple. -/
theorem relation (Allowed : ((i : ι) → J i) → Prop)
    (value : W → ∀ i, J i)
    (spec : ∀ a i j, Symbol.Uses (colour a i) j ↔ j = value a i)
    (move : ∀ t : {t : (∀ i, J i) // ¬ Allowed t}, ((i : ι) → D i (t.val i)) → G)
    (vary : ∀ t : {t : (∀ i, J i) // ¬ Allowed t}, G → ∀ i, Equiv.Perm (D i (t.val i)))
    (shifted : ∀ t z k i, output base (z - move t k) i =
      colour (ctx z) i (update (digits z i) (t.val i) (vary t z i (k i)))) :
    (∀ t, ∀ f : ∀ i, Q (prev i) → D i (t.val i),
      Exact E (offsets w (fun e => move t (fun i => f i (e (prev i)))))) ↔
      ∀ a, Allowed (value a) := by
  classical
  have eq (t) := forbid base prev cycle ctx digits onto colour _ (move t) (vary t) (shifted t)
  constructor
  · intro test a
    by_contra bad
    let t := (⟨value a,bad⟩ : {t : (∀ i, J i) // ¬ Allowed t})
    exact (eq t).mp (test t) a (fun i => (spec a i _).mpr rfl)
  · intro ok t
    apply (eq t).mpr
    intro a all
    have e : t.val = value a := funext (fun i => (spec a i _).mp (all i))
    exact t.property (e.symm ▸ ok a)

omit cycle onto in
theorem digit_sub {L : Type} [DecidableEq L] {K : L → Type} [∀ j, AddCommGroup (K j)]
    (x : ∀ j, K j) (j : L) (v : K j) :
    x - update (0 : ∀ j, K j) j v = update x j (x j - v) := by
  funext l
  by_cases h : l = j
  · subst l; simp
  · simp [update_of_ne h]

omit onto
variable [AddCommGroup W] [∀ i j, AddCommGroup (D i j)]
    (π : G →+ W × (∀ i j, D i j)) (lift : W × (∀ i j, D i j) → G)

def digitMove (tag : ∀ i, J i) (k : ∀ i, D i (tag i)) : G :=
  lift (0,fun i => update 0 (tag i) (k i))

/-- The selected private digits need only be additive projections, so
the input may contain additional coordinates and high digits. -/
theorem projected_forbid (right : RightInverse lift π)
    (read : ∀ z i, output base z i = colour (π z).1 i ((π z).2 i))
    (tag : ∀ i, J i) :
    (∀ f : ∀ i, Q (prev i) → D i (tag i),
      Exact E (offsets w (fun e => digitMove lift tag (fun i => f i (e (prev i)))))) ↔
      ∀ a, ¬∀ i, Symbol.Uses (colour a i) (tag i) := by
  refine forbid base prev cycle (fun z => (π z).1) (fun z => (π z).2)
    right.surjective colour tag (digitMove lift tag)
    (fun z i => Equiv.subLeft ((π z).2 i (tag i))) ?_
  intro z k i
  rw [read,map_sub,digitMove,right]
  simp [digit_sub]

theorem projected_relation (right : RightInverse lift π)
    (read : ∀ z i, output base z i = colour (π z).1 i ((π z).2 i))
    (Allowed : ((i : ι) → J i) → Prop)
    (value : W → ∀ i, J i)
    (spec : ∀ a i j, Symbol.Uses (colour a i) j ↔ j = value a i) :
    (∀ t : {t : (∀ i, J i) // ¬ Allowed t}, ∀ f : ∀ i, Q (prev i) → D i (t.val i),
      Exact E (offsets w (fun e => digitMove lift t.val (fun i => f i (e (prev i)))))) ↔
      ∀ a, Allowed (value a) := by
  have eq := projected_forbid base prev cycle colour π lift right read
  constructor
  · intro test a
    by_contra bad
    exact (eq (value a)).mp (test ⟨_,bad⟩) a (fun i => (spec a i _).mpr rfl)
  · intro ok t
    apply (eq t.val).mpr
    intro a all
    have e : t.val = value a := funext (fun i => (spec a i _).mp (all i))
    exact t.property (e.symm ▸ ok a)

omit cycle [Fintype ι] [Nonempty ι] in
/-- A single cycle through all copies suffices. Exclude every
nonconstant tuple of labels. Liveness fills the unused entries when
comparing any two copies. -/
theorem agree_iff {L : Type} [Nontrivial ι] (live : ι → L → Prop)
    (some_live : ∀ i, ∃ l, live i l) :
    (∀ t : ι → L, (∀ i, live i (t i)) → ∀ i j, t i = t j) ↔
      ∃ l, ∀ i m, live i m ↔ m = l := by
  classical
  constructor
  · intro h
    apply Symbol.singleton live some_live
    intro i j ne l m hi hj
    choose t ht using some_live
    let u := update (update t i l) j m
    have hu (k) : live k (u k) := by
      by_cases kj : k = j
      · subst k; simpa [u] using hj
      by_cases ki : k = i
      · subst k; simpa [u,ne] using hi
      simpa [u,ki,kj] using ht k
    simpa [u,ne] using h u hu i j
  · rintro ⟨l,hl⟩ t ht i j
    exact ((hl i _).mp (ht i)).trans ((hl j _).mp (ht j)).symm

section Copies
variable {L : Type} [DecidableEq L] [Nontrivial ι]
    {K : ι → L → Type} [∀ i j, AddCommGroup (K i j)]
    (c : W → ∀ i, ((j : L) → K i j) → Q i)
    (proj : G →+ W × (∀ i j, K i j)) (pick : W × (∀ i j, K i j) → G)

theorem copies (right : RightInverse pick proj)
    (read : ∀ z i, output base z i = c (proj z).1 i ((proj z).2 i))
    (live : ∀ a i, ∃ l, Symbol.Uses (c a i) l) :
    (∀ t : ι → L, ¬ (∀ i j, t i = t j) → ∀ f : ∀ i, Q (prev i) → K i (t i),
      Exact E (offsets w (fun e => digitMove pick t (fun i => f i (e (prev i)))))) ↔
      ∃ S : W → L, ∀ i a l, Symbol.Uses (c a i) l ↔ l = S a := by
  classical
  have eq := projected_forbid base prev cycle c proj pick right read
  constructor
  · intro pass
    have h (a) := (agree_iff (fun i => Symbol.Uses (c a i)) (live a)).mp
      (fun t ht => by_contra (fun bad => (eq t).mp (pass t bad) a ht))
    choose S hs using h
    exact ⟨S,fun i a l => hs a i l⟩
  · rintro ⟨S,hs⟩ t bad
    exact (eq t).mpr fun a all => bad fun i j =>
      ((hs i a _).mp (all i)).trans ((hs j a _).mp (all j)).symm

end Copies
end Channel
end QuarterTurns
