import QuarterTurns.Slots
import QuarterTurns.Frame

/-! A common line permutation for two seed tests. Inspired by the two
shared seed inversions in TranslationTiling/FiniteCompiler/SharedSeedInverse.
The clock factors here have arbitrary sizes. The inactive part uses the
first clock coordinate, while the active part uses a private block. -/
namespace QuarterTurns.Seed
open Function Blocks Position
variable {A B V K I J : Type} [AddCommGroup A] [AddCommGroup B]

structure Layout (V A : Type) [AddCommGroup A] where
  slot : V → Option A
  move : A → V → V
  inj : ∀ a, Injective (move a)
  read : ∀ a v, slot (move a v) = (slot v).map (· + a)
  fixed : ∀ v, slot v = none → ∀ a, move a v = move 0 v

namespace Layout
variable (L : Layout V A) (C : Blocks.Clock A B) (s : A × B) (P : K ≃ Slot I J A B)

def colour (v : V) (x : K) : A × B :=
  match L.slot v with
  | none => label (P x)
  | some h => (h,0)

def privateOut (v : V) (x : K) (t : A × B) : K :=
  match L.slot v with
  | none => P.symm (advance t (P x))
  | some _ => x

def output (v : V) (d : A × B) (x : K) : (A × B) × K :=
  (C.e d + L.colour P v x, L.privateOut P v x (s-C.ρ d))

theorem active [Nontrivial A] [Nontrivial B] [Nonempty K] (v : V) :
    Frame.Active (L.colour P v) ↔ L.slot v = none := by
  cases h : L.slot v with
  | some a => simp [Frame.Active,colour,h]
  | none =>
    obtain ⟨k⟩ := ‹Nonempty K›
    constructor
    · exact fun _ => rfl
    · intro _
      cases P k with
      | inl p =>
        obtain ⟨x,y,hxy⟩ := exists_pair_ne A
        exact ⟨P.symm (.inl (p.1,x)),P.symm (.inl (p.1,y)),by simp [colour,h,label,hxy]⟩
      | inr p =>
        obtain ⟨x,y,hxy⟩ := exists_pair_ne B
        exact ⟨P.symm (.inr (p.1,x)),P.symm (.inr (p.1,y)),by simp [colour,h,label,hxy]⟩

theorem recover {v w : V} {d e : A × B} {x y : K}
    (line : L.move (s-C.ρ d).1 v = L.move (s-C.ρ e).1 w)
    (out : L.output C s P v d x = L.output C s P w e y) :
    v = w ∧ d = e ∧ x = y := by
  have tags := congrArg L.slot line
  rw [L.read,L.read] at tags
  cases hv : L.slot v <;> cases hw : L.slot w <;> simp [hv,hw] at tags
  · rw [L.fixed _ hv,L.fixed _ hw] at line
    have eq : run C s P P d x = run C s P P e y := by
      simpa only [output,colour,privateOut,hv,hw,run] using out
    have de := run_injective C s P P (a₁ := (d,x)) (a₂ := (e,y)) eq
    exact ⟨L.inj 0 line,Prod.mk.inj de⟩
  · rename_i a b
    simp only [output,colour,privateOut,hv,hw,Prod.mk.injEq] at out
    let u : Slot Unit Unit A B := .inl ((),a)
    let t : Slot Unit Unit A B := .inl ((),b)
    have eq : step C s (d,u) = step C s (e,t) := by
      exact Prod.ext out.1 (by simp [step,advance,u,t,tags])
    have de := (Prod.mk.inj (step_injective C s eq)).1
    subst e
    exact ⟨L.inj _ line,rfl,out.2⟩

variable {W : Type} (src dst : W ≃ V)

def Z (v : W) (d : A × B) : W := dst.symm (L.move (s-C.ρ d).1 (src v))

theorem joint :
    Injective (fun p : W × (A × B) × K =>
      (L.Z C s src dst p.1 p.2.1,L.output C s P (src p.1) p.2.1 p.2.2)) := by
  rintro ⟨v,d,x⟩ ⟨w,e,y⟩ he
  simp only [Z,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at he
  obtain ⟨h,rfl,rfl⟩ := L.recover C s P he.1 he.2
  rw [src.injective h]

theorem auxiliary [Fintype W] [Fintype A] [Fintype B] [Fintype K] :
    Bijective (fun p : W × (A × B) × K =>
      (L.Z C s src dst p.1 p.2.1,L.output C s P (src p.1) p.2.1 p.2.2)) :=
  (L.joint C s P src dst).bijective_of_finite

theorem parallel {p : ℕ} [NeZero p] [Fintype A] [Fintype B] [Fintype K]
    (src dst : Digit p ≃ V) (rev : Bool) (extra : A × B) :
    Bijective (parallelMap rev
      (fun v x => L.Z C s src dst v x.1)
      (fun v (x : (A × B) × K) =>
        let t := L.output C s P (src v) x.1 x.2
        (t.1+extra,t.2))) := by
  apply parallel_bijective
  rintro ⟨v,d,x⟩ ⟨w,e,y⟩ he
  simp only [Prod.mk.injEq,add_left_inj] at he
  exact L.joint C s P src dst (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))

end Layout
def everywhere (V A : Type) [AddCommGroup A] : Layout V A where
  slot := fun _ => none
  move := fun _ v => v
  inj := fun _ => injective_id
  read := fun _ _ => rfl
  fixed := fun _ _ _ => rfl

/-- A single active slot, with the remaining positions in A-blocks. -/
def single (I A : Type) [AddCommGroup A] : Layout (Option (I × A)) A where
  slot := Option.map Prod.snd
  move := fun a => Option.map (fun p => (p.1,p.2+a))
  inj := by
    intro a x y
    cases x <;> cases y <;> simp [Prod.ext_iff]
  read := by intro a v; cases v <;> rfl
  fixed := by intro v; cases v <;> simp

open Slots
variable {m n k : ℕ}

def first (b : B) : Layout (Regions m n k A B) A where
  slot
    | .inl _ => none
    | .inr (.inl p) => some p.2
    | .inr (.inr p) => some p.2.1
  move := fun a => rotate a b
  inj := fun a => (shared a b).1
  read := by
    intro a v
    rcases v with x|(y|z) <;> rfl
  fixed := by
    rintro (x|(y|z)) h <;> simp_all [rotate]

def second (a : A) : Layout (Regions m n k A B) B where
  slot
    | .inl p => some p.2
    | .inr (.inl _) => none
    | .inr (.inr p) => some p.2.2
  move := fun b => rotate a b
  inj := fun b => (shared a b).1
  read := by
    intro b v
    rcases v with x|(y|z) <;> rfl
  fixed := by
    rintro (x|(y|z)) h <;> simp_all [rotate]

theorem same_position (a : A) (b : B) (v : Regions m n k A B) :
    (first b).move a v = (second a).move b v := rfl

theorem disjoint (a : A) (b : B) (v : Regions m n k A B) :
    ¬ ((first b).slot v = none ∧ (second a).slot v = none) := by
  rcases v with x|(y|z) <;> simp [first,second]

theorem both_live (a : A) (b : B) (hm : 0 < m) (hn : 0 < n) :
    (∃ v : Regions m n k A B, (first b).slot v = none) ∧
    (∃ v : Regions m n k A B, (second a).slot v = none) :=
  ⟨⟨.inl (⟨0,hm⟩,0),rfl⟩,⟨.inr (.inl (⟨0,hn⟩,0)),rfl⟩⟩

/-- A chosen source or destination occupies the active slot. The output
uses the same fixed enumeration for either choice. -/
noncomputable def place [DecidableEq V] (e : V ≃ Option (I × A)) (p : V) :
    V ≃ Option (I × A) := (Equiv.swap p (e.symm none)).trans e

theorem chosen [DecidableEq V] (e : V ≃ Option (I × A)) (p v : V) :
    (single I A).slot (place e p v) = none ↔ v = p := by
  have eq : place e p p = none := by simp [place]
  change Option.map Prod.snd (place e p v) = none ↔ _
  rw [Option.map_eq_none_iff,← eq,(place e p).injective.eq_iff]

omit [AddCommGroup A] in
theorem away [DecidableEq V] (e : V ≃ Option (I × A)) (p q v : V)
    (base : e p = none) (hp : v ≠ p) (hq : v ≠ q) :
    place e p v = place e q v := by
  have he : e.symm none = p := e.symm_apply_eq.mpr base.symm
  simp [place,he,Equiv.swap_apply_of_ne_of_ne hq hp]

omit [AddCommGroup A] [AddCommGroup B] in
theorem position_count (L : ℕ) [NeZero L] [Fintype A] [Fintype B]
    (sz : L = m*Fintype.card B + (n*Fintype.card A + k*(Fintype.card A*Fintype.card B))) :
    Nonempty (Digit L ≃ Regions m n k A B) :=
  ⟨Fintype.equivOfCardEq (by simp [Digit,Regions,ZMod.card,sz])⟩

omit [AddCommGroup A] in
theorem single_count (L : ℕ) [NeZero L] [Fintype A]
    (res : L ≡ 1 [MOD Fintype.card A]) :
    ∃ r : ℕ, Nonempty (Digit L ≃ Option (Fin r × A)) := by
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ L from NeZero.pos L)).mp res.symm
  refine ⟨r,⟨Fintype.equivOfCardEq ?_⟩⟩
  simp [Digit,ZMod.card]
  rw [Nat.mul_comm r]
  have := NeZero.pos L
  omega

end QuarterTurns.Seed
