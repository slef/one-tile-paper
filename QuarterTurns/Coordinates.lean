import QuarterTurns.Probe

/-! Extracting the two coordinate maps from the selector and run tests.
The selector is only required to be active somewhere on its line. -/
namespace QuarterTurns.Coordinates
open Function Read QuarterTurns.Order PositionSeed Position
variable {N p q : ℕ}

def Hit (P : ZMod p → ZMod p) (h : ZMod p) :=
  ∃ (K A : Type) (f : ZMod p → K → A),
    (∃ i, Frame.Active (f i)) ∧ (∀ i, Frame.Active (f i) → P i = h) ∧
    ∀ k, ∃ U, Respects (fun z : Cell => (P z.1 = h,f z.1 k)) U

def pins (P : ZMod p → ZMod p) (X : ZMod N → ZMod N) (t : ZMod N) (i : ℤ) :=
  (P i = 0 ∧ X i = t) ∨ (P i = 1 ∧ X i = t+1) ∨ (P i = 2 ∧ X i = t+2)

structure Ready (p : ℕ) : Prop where
  hit : ∀ h : ZMod p, Hit id h
  run : ∀ {S T : ℤ → Prop}, Triples.Layout S T → Probe.Test p S

theorem along {Y : Type} (f : ℤ → Y) : ∃ U, Respects (fun z : Cell => f z.1) U := by
  have empty : Triples.Layout (fun _ => False) (fun _ => False) :=
    ⟨by simp,fun _ _ _ _ h => h.elim⟩
  exact ⟨_,empty.respects _ (fun _ _ _ h => h.elim) (fun _ _ _ _ => rfl)⟩

theorem across {Y : Type} (f : ℤ → Y) : ∃ U, Respects (fun z : Cell => f z.2) U := by
  obtain ⟨U,h⟩ := along f
  exact ⟨_,Move.swap.respects h (fun _ _ he => he)⟩

section
variable {r s a b c d : ℕ} [Fact a.Prime] [Fact b.Prime] [Fact c.Prime] [Fact d.Prime]
    (F : PairData p r s a b c d)

theorem selector (h : ZMod p) (t : ZMod c) (y : Digit r) :
    let E := F.choices.select h
    let f := fun i k => useful (E.L t) E.src F.P i k y
    (∀ i, Frame.Active (f i) ↔ i = h) ∧
      ∀ k, ∃ U, Respects (fun z : Cell => ((z.1 : ZMod p) = h,f z.1 k)) U := by
  intro E f
  refine ⟨fun i => ?_,fun k => along (fun j => ((j : ZMod p) = h,f j k))⟩
  exact ((F.choices.select h).activity F.P F.Q i 0 t y 0).1.trans (F.choices.selected h i).1

include F in
theorem ready : Ready p where
  hit := by
    intro h
    obtain ⟨act,tile⟩ := selector F h 0 0
    exact ⟨_,_,_,⟨h,(act h).mpr rfl⟩,fun i => (act i).mp,tile⟩
  run := Probe.test F

end

theorem prime_ready (N i : ℕ) : Ready (Parameters.prime N (i+2)) := by
  let fact (j : ℕ) : Fact (Parameters.prime N j).Prime := ⟨Parameters.isPrime N j⟩
  obtain ⟨F⟩ := supply_pair N (i := i) (j := i+1) (h := i+2)
    (k := i+3) (l := i+4) (x := i+5) (y := i+6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ready F

variable [Fact p.Prime] [NeZero N]
structure Axis (p q : ℕ) [Fact p.Prime] (X : ZMod N → ZMod N) : Prop where
  passes : ∃ P : ZMod p → ZMod p, (∀ h, Hit P h) ∧
    (∀ t, Probe.Test q (fun i => Member t (P i))) ∧ (∀ t, Probe.Test q (pins P X t))

theorem identity_axis (hp : 3 < p) (a : Ready p) (b : Ready q) :
    Axis p q (id : ZMod N → ZMod N) :=
  ⟨id,a.hit,fun t => b.run (Triples.interval hp.le t),
    fun t => b.run (Triples.marked_interval hp.le t)⟩

variable {X : ZMod N → ZMod N}

theorem Axis.recover (h : Axis p q X) (hp : 3 < p) (co : N.Coprime p) (hq : ¬ 3 ∣ q) :
    ∃ b a, ∀ i : ℤ, X (Move.line b a i) = i := by
  obtain ⟨P,hit,first,last⟩ := h.passes
  have onto : Surjective P := by
    intro t
    obtain ⟨_,_,_,⟨i,hi⟩,eq,_⟩ := hit t
    exact ⟨i,eq i hi⟩
  let e := Equiv.ofBijective P (Finite.surjective_iff_bijective.mp onto)
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (X 0)
  rcases Order.recover hp co e X (fun t => (first t).runs hq) (fun t => (last t).runs hq)
    with ⟨_,inc⟩|⟨_,dec⟩
  · exact ⟨false,a,fun i => by rw [inc]; simp [Move.line,Move.sign,ha]⟩
  · exact ⟨true,a,fun i => by rw [dec]; simp [Move.line,Move.sign,ha]⟩

end QuarterTurns.Coordinates
