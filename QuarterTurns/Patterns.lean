import QuarterTurns.SharedTurns
import QuarterTurns.Parameters

/-! The three position prescriptions on a common line. The inactive
blocks can use different alphabets, but the physical test offsets will
be identical in all three cases. -/
namespace QuarterTurns.PositionSeed
open Function Position Layers Blocks Lift Seed

variable {p r q : ℕ} {A B C D I J K M V : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]

structure Recipe (p : ℕ) (A C : Type) [AddCommGroup A] [AddCommGroup C] where
  V : Type
  src : Digit p ≃ V
  dst : Digit p ≃ V
  L : C → Layout V A
  R : A → Layout V C
  agree : ∀ a c v, (L c).move a v = (R a).move c v
  independentL : ∀ c v, (L c).slot v = (L 0).slot v
  independentR : ∀ a v, (R a).slot v = (R 0).slot v

namespace Recipe
variable (E : Recipe p A C)

def firstLive (v : Digit p) := (E.L 0).slot (E.src v) = none
def secondLive (v : Digit p) := (E.R 0).slot (E.src v) = none

def plain (p : ℕ) (A C : Type) [AddCommGroup A] [AddCommGroup C] : Recipe p A C where
  V := Digit p
  src := Equiv.refl _
  dst := Equiv.refl _
  L := fun _ => everywhere _ _
  R := fun _ => everywhere _ _
  agree := fun _ _ _ => rfl
  independentL := fun _ _ => rfl
  independentR := fun _ _ => rfl

variable {m n k : ℕ}

def split (e : Digit p ≃ Slots.Regions m n k A C) : Recipe p A C where
  V := Slots.Regions m n k A C
  src := e
  dst := e
  L := Seed.first
  R := Seed.second
  agree := Seed.same_position
  independentL := by rintro c (v|(w|t)) <;> rfl
  independentR := by rintro a (v|(w|t)) <;> rfl

def follow (a : A) : Layout (Option (I × A)) C where
  slot := fun _ => none
  move := fun _ => (single I A).move a
  inj := fun _ => (single I A).inj a
  read := fun _ _ => rfl
  fixed := fun _ _ _ => rfl

noncomputable def atPoint (e : Digit p ≃ Option (I × A)) (h : Digit p) : Recipe p A C where
  V := Option (I × A)
  src := place e h
  dst := e
  L := fun _ => single _ _
  R := follow
  agree := fun _ _ _ => rfl
  independentL := fun _ _ => rfl
  independentR := fun _ _ => rfl

theorem activity [Nontrivial A] [Nontrivial B] [Nontrivial C] [Nontrivial D]
    (P : Digit r ≃ Slot I J A B) (Q : Digit q ≃ Slot K M C D)
    (v : Digit p) (a : A) (c : C) (y : Digit r) (z : Digit q) :
    (Frame.Active (fun x => useful (E.L c) E.src P v x y) ↔ E.firstLive v) ∧
    (Frame.Active (fun x => useful (E.R a) E.src Q v x z) ↔ E.secondLive v) := by
  constructor
  · rw [firstLive,← E.independentL c,← Layout.active (P := P)]
    simp [Frame.Active,useful]
  · rw [secondLive,← E.independentR a,← Layout.active (P := Q)]
    simp [Frame.Active,useful]

end Recipe

structure Patterns (p : ℕ) (A C : Type) [AddCommGroup A] [AddCommGroup C] where
  separate : Recipe p A C
  select : Digit p → Recipe p A C
  disjoint : ∀ v, ¬ (separate.firstLive v ∧ separate.secondLive v)
  both : (∃ v, separate.firstLive v) ∧ (∃ v, separate.secondLive v)
  selected : ∀ h v, ((select h).firstLive v ↔ v = h) ∧ (select h).secondLive v

theorem patterns [NeZero p] [Fintype A] [Fintype C]
    (co : (Fintype.card C).Coprime (Fintype.card A))
    (ha : 1 < Fintype.card A) (hc : 1 < Fintype.card C)
    (large : 2*(Fintype.card A * Fintype.card C) < p)
    (res : p ≡ 1 [MOD Fintype.card A * Fintype.card C]) :
    Nonempty (Patterns p A C) := by
  obtain ⟨m,n,k,hm,hn,sz⟩ := Slots.sizes co ha hc large res
  obtain ⟨e⟩ := position_count p sz
  obtain ⟨t,⟨f⟩⟩ := single_count (A := A) p (res.of_dvd (dvd_mul_right _ _))
  refine ⟨Recipe.split e,Recipe.atPoint f,fun v => Seed.disjoint _ _ (e v),?_,
    fun h v => ⟨Seed.chosen f h v,rfl⟩⟩
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := Seed.both_live (k := k) (0 : A) (0 : C) hm hn
  refine ⟨⟨e.symm x,?_⟩,⟨e.symm y,?_⟩⟩
  · change (Seed.first (0 : C)).slot (e (e.symm x)) = none
    rw [e.apply_symm_apply]; exact hx
  · change (Seed.second (0 : A)).slot (e (e.symm y)) = none
    rw [e.apply_symm_apply]; exact hy

theorem plain_spec (p : ℕ) (A C : Type) [AddCommGroup A] [AddCommGroup C]
    (v : Digit p) (a : A) (c : C) :
    let E := Recipe.plain p A C
    E.firstLive v ∧ E.secondLive v ∧ E.dst.symm ((E.L c).move a (E.src v)) = v :=
  ⟨rfl,rfl,rfl⟩

end QuarterTurns.PositionSeed
