import QuarterTurns.Coordinates
import QuarterTurns.Rectangles

/-! The coordinate and rectangle tests of Section 5. Only the products
of the row and column bits are sent to the common vertex. -/
namespace QuarterTurns.Grid
open Coordinates Read Periodic Parameters

variable {N p q : ℕ} [Fact p.Prime] [Fact q.Prime]

structure Sizes (N p q : ℕ) : Prop where
  hp : 3 < p
  hq : 3 < q
  cp : N.Coprime p
  cq : N.Coprime q
  rp : Ready p
  rq : Ready q

theorem sizes (N i j : ℕ) (h : 0 < N) :
    Sizes N (prime N (i+2)) (prime N (j+2)) :=
  ⟨by have := large N (i+2); omega,by have := large N (j+2); omega,
    (avoids h _).symm,(avoids h _).symm,prime_ready N i,prime_ready N j⟩

theorem not_three (hp : 3 < p) : ¬ 3 ∣ p := by
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (Fact.out : p.Prime)).mp h
  omega

abbrev Rows (l : List Shape) := {s // s ∈ l}

def column (s : Shape) (i : ZMod N) := ∃ x ∈ s, i = (x.1 : ZMod N)
def row (s : Shape) (i : ZMod N) := ∃ x ∈ s, i = (x.2 : ZMod N)

variable (l : List Shape) (X Y : ZMod N → ZMod N)

def label (z : Cell) (t : Rows l) :=
  column t.val (X z.1) ∧ row t.val (Y z.2)

theorem identity_label (N : ℕ) :
    label l (@id (ZMod N)) id = Rectangles.word (N,l) := by
  funext z t
  simp only [label,id_eq,column,row,ZMod.intCast_eq_intCast_iff,
    Rectangles.word,Rectangles.bit]

variable [NeZero N] {l X Y} {B : Set (Bool × Cell)} {n : ℤ}

structure Solution (N p q : ℕ) [NeZero N] [Fact p.Prime] [Fact q.Prime] (l : List Shape) where
  X : ZMod N → ZMod N
  Y : ZMod N → ZMod N
  x : Axis p q X
  y : Axis q p Y
  common : Set (Bool × Cell)
  tile : Respects (label l X Y) common

variable (size : Sizes N p q)
include size

theorem encode (tile : Respects (Rectangles.word (N,l)) B) :
    Nonempty (Solution N p q l) :=
  ⟨id,id,identity_axis size.hp size.rp size.rq,
    identity_axis size.hq size.rq size.rp,B,by rwa [identity_label]⟩

theorem normalize (x : Axis p q X) (y : Axis q p Y) :
    ∃ M : Move, ∀ z, label l X Y (M.cell z) = Rectangles.word (N,l) z := by
  obtain ⟨b,a,hx⟩ := x.recover size.hp size.cp (not_three size.hq)
  obtain ⟨c,d,hy⟩ := y.recover size.hq size.cq (not_three size.hp)
  refine ⟨Move.signed b c a d,fun z => ?_⟩
  rw [← identity_label]
  funext t
  change (column t.val (X (Move.line b a z.1)) ∧ row t.val (Y (Move.line c d z.2))) = _
  rw [hx,hy]
  rfl

theorem decode (s : Solution N p q l) :
    ∃ U, Respects (Rectangles.word (N,l)) U ∧
      ∀ n, Repeats n s.common → Repeats n U := by
  obtain ⟨M,eq⟩ := normalize (l := l) size s.x s.y
  exact ⟨M.pull s.common,M.respects s.tile (fun u v h => (eq u).symm.trans (h.trans (eq v))),
    fun _ h => M.repeats h⟩

theorem iff_solution :
    Rectangles.Problem (N,l) ↔ 6 ≤ N ∧ 3 ∣ N ∧ Nonempty (Solution N p q l) := by
  refine and_congr_right' (and_congr_right' ⟨?_,?_⟩)
  · rintro ⟨_,tile⟩
    exact encode size tile
  · rintro ⟨s⟩
    obtain ⟨U,h,_⟩ := decode size s
    exact ⟨U,h⟩

end QuarterTurns.Grid
