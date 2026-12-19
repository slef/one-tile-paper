import QuarterTurns.Patterns

/-! A pair of position channels from seven fresh primes. The offsets
are fixed across changes of the activity pattern. -/
namespace QuarterTurns.PositionSeed
open Function Position Layers Blocks Lift Orbit Parameters

variable {p r q a b c d : ℕ} [Fact a.Prime] [Fact b.Prime] [Fact c.Prime] [Fact d.Prime]

structure PairData (p r q a b c d : ℕ) [Fact a.Prime] [Fact b.Prime]
    [Fact c.Prime] [Fact d.Prime] where
  A : Eigen.Data a
  B : Eigen.Data b
  C : Eigen.Data c
  D : Eigen.Data d
  m : Clock.Multiplier (ZMod a)
  n : Clock.Multiplier (ZMod b)
  u : Clock.Multiplier (ZMod c)
  v : Clock.Multiplier (ZMod d)
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  P : Digit r ≃ Slot (Fin i) (Fin j) (ZMod a) (ZMod b)
  Q : Digit q ≃ Slot (Fin k) (Fin l) (ZMod c) (ZMod d)
  choices : Patterns p (ZMod a) (ZMod c)

namespace PairData
variable (F : PairData p r q a b c d) (E : Recipe p (ZMod a) (ZMod c))

def graph := pairGraph E.L E.R E.src E.dst F.P F.Q

noncomputable def turn := turnPair (p := p) (r := r) (q := q) F.A F.B F.C F.D

def firstOffsets := firstTest (p := p) (r := r) (q := q) (c := c) (d := d) F.m F.n

def secondOffsets (x : Offsets p q (ZMod c) (ZMod d) × Inputs r (ZMod a) (ZMod b)) :=
  flip (firstTest F.u F.v x)

theorem correct [NeZero p] [NeZero r] [NeZero q] :
    Exact (F.graph E) (Prod.map base spare) ∧
    (∀ k, Exact (F.graph E) (fun x => spin F.turn k (F.firstOffsets x))) ∧
    (∀ k, Exact (F.graph E) (fun x => spin F.turn k (F.secondOffsets x))) ∧
    ∀ w s t y z,
      (Frame.Active (fun x => useful (E.L t) E.src F.P w x y) ↔ E.firstLive w) ∧
      (Frame.Active (fun x => useful (E.R s) E.src F.Q w x z) ↔ E.secondLive w) :=
  ⟨basic _ _ _ _ _ _,
    first_turns F.A F.B F.C F.D E.L E.R E.src E.dst F.P F.Q F.m F.n,
    second_turns F.A F.B F.C F.D E.L E.R E.src E.dst F.P F.Q F.u F.v E.agree,
    E.activity F.P F.Q⟩

end PairData

section
local instance primeFact (N i : ℕ) : Fact (prime N i).Prime := ⟨isPrime N i⟩

theorem multiplier (N i : ℕ) : Nonempty (Clock.Multiplier (ZMod (prime N i))) := by
  have large := Parameters.large N i
  have root := Eigen.prime _ (mod_four N i)
  apply Clock.exists_multiplier
  · rw [ZMod.ringChar_zmod_n]; omega
  · intro h
    have := root.two
    simp [h] at this
  · rw [ZMod.card]; omega

theorem privates (N : ℕ) {i j k : ℕ} (hi : i < k) (hj : j < k) (ne : i ≠ j) :
    ∃ m n, Nonempty (Digit (prime N k) ≃
      Slot (Fin m) (Fin n) (ZMod (prime N i)) (ZMod (prime N j))) := by
  apply Slots.private_blocks
  · rw [ZMod.card,ZMod.card]; exact coprime N ne.symm
  · rw [ZMod.card]; exact (isPrime N i).one_lt
  · simp only [Digit,ZMod.card]
    have := (Parameters.pair N hi hj ne).1
    omega

/-- The order permits gaps, so two lines can take their primes from a
single supply interleaved with the frame, address and ordinary channels. -/
theorem supply_pair (N : ℕ) {i j h k l x y : ℕ}
    (ij : i < j) (jh : j < h) (hk : h < k) (kl : k < l) (lx : l < x) (xy : x < y) :
    Nonempty (PairData (prime N h) (prime N x) (prime N y) (prime N i)
      (prime N k) (prime N j) (prime N l)) := by
  obtain ⟨m⟩ := multiplier N i
  obtain ⟨n⟩ := multiplier N k
  obtain ⟨u⟩ := multiplier N j
  obtain ⟨v⟩ := multiplier N l
  obtain ⟨s,t,⟨P⟩⟩ := privates N (i := i) (j := k) (k := x) (by omega) (by omega) (by omega)
  obtain ⟨w,z,⟨Q⟩⟩ := privates N (i := j) (j := l) (k := y) (by omega) (by omega) (by omega)
  have size := Parameters.pair N (ij.trans jh) jh ij.ne
  have opts : Nonempty (Patterns (prime N h) (ZMod (prime N i)) (ZMod (prime N j))) := by
    apply patterns <;> simp only [ZMod.card]
    · exact coprime N ij.ne.symm
    · exact (isPrime N i).one_lt
    · exact (isPrime N j).one_lt
    · exact size.1
    · exact size.2.of_dvd (dvd_mul_left _ _)
  obtain ⟨opts⟩ := opts
  exact ⟨Eigen.prime _ (mod_four N i),Eigen.prime _ (mod_four N k),
    Eigen.prime _ (mod_four N j),Eigen.prime _ (mod_four N l),m,n,u,v,s,t,w,z,P,Q,opts⟩

end
end QuarterTurns.PositionSeed
