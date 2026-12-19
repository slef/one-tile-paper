import QuarterTurns.Circuit

/-! Uniform reduction to the address and coordinate constraints. The
abstract binary addresses can be replaced by arbitrary axis alphabets
with distinct zero and one, including the prime fields of the construction. -/
namespace QuarterTurns.Circuit
open Grid Parameters Read

variable {N p q : ℕ} [Fact p.Prime] [Fact q.Prime] {l : List Shape}
    {D : Axes N p q l → Type} [∀ i, Zero (D i)] [∀ i, One (D i)]

theorem Labels.bar_eq (s : Labels N p q l) (h : s.Valid D) (z : Cell) (t : Rows l) :
    s.bar z t = (column t.val (s.X z.1),Grid.row t.val (s.Y z.2)) := by
  have eq := congrFun (network.equal h.2.2.1) z
  exact Prod.ext (congrFun eq (.col t)).symm (congrFun eq (.row t)).symm

theorem Labels.bar_tilings [NeZero N] (s : Labels N p q l) (h : s.Valid D)
    (size : Sizes N p q) (t : Rows l) : ∃ U, Respects (BarVertex.pair N t.val) U := by
  obtain ⟨hx,hy,_⟩ := s.recover h
  obtain ⟨b,a,x⟩ := hx.recover size.hp size.cp (not_three size.hq)
  obtain ⟨c,d,y⟩ := hy.recover size.hq size.cq (not_three size.hp)
  let M := Move.signed b c a d
  have eq (z : Cell) : s.bar (M.cell z) t = BarVertex.pair N t.val z := by
    rw [s.bar_eq h]
    change (column t.val (s.X (Move.line b a z.1)),Grid.row t.val (s.Y (Move.line c d z.2))) = _
    rw [x,y]
    rfl
  obtain ⟨U,hU⟩ := h.2.2.2.1 t
  exact ⟨_,M.respects hU (fun u v he => (eq u).symm.trans (he.trans (eq v)))⟩

theorem characterize [NeZero N] [∀ i, NeZero (1 : D i)] (size : Sizes N p q) :
    (∃ s : Labels N p q l, s.Valid D) ↔
      (∀ t : Rows l, ∃ U, Respects (BarVertex.pair N t.val) U) ∧
      ∃ U, Respects (Rectangles.word (N,l)) U := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨B,hB⟩ := h.2.2.2.2
    obtain ⟨U,hu,_⟩ := s.decode size h hB
    exact ⟨s.bar_tilings h size,U,hu⟩
  · exact fun h => ⟨_,valid size h.1 h.2⟩

local instance primeFact (N i : ℕ) : Fact (prime N i).Prime := ⟨isPrime N i⟩

/-- Two disjoint seven-prime blocks are used for the coordinate pairs. -/
def Problem (d : Rectangles.Data) :=
  6 ≤ d.1 ∧ 3 ∣ d.1 ∧
  ∃ s : Labels d.1 (prime d.1 2) (prime d.1 9) d.2, s.Valid (fun _ => Fin 2)

theorem change_axes [NeZero N] [∀ i, NeZero (1 : D i)] (size : Sizes N p q) :
    Problem (N,l) ↔ 6 ≤ N ∧ 3 ∣ N ∧ ∃ s : Labels N p q l, s.Valid D := by
  unfold Problem
  exact and_congr_right' (and_congr_right'
    ((characterize (sizes N 0 7 (NeZero.pos _))).trans (characterize size).symm))

theorem correct (i : Source.Input) :
    Source.Problem i ↔ Problem (Rectangles.encode i) := by
  unfold Rectangles.encode
  split
  · rename_i h
    obtain ⟨big,div⟩ := Rectangles.size h
    have nz : NeZero (Rectangles.period i) := ⟨by omega⟩
    rw [Rectangles.correct h]
    unfold Rectangles.data Problem
    have s := sizes (Rectangles.period i) 0 7 (NeZero.pos _)
    exact (iff_valid s big div (BarVertex.tiling h)).trans
      ((and_iff_right big).trans (and_iff_right div)).symm
  · rename_i h
    exact iff_of_false (fun p => h ((Source.completion_iff i).mp p).1)
      (fun p => (by decide : ¬ 6 ≤ 0) p.1)

theorem reduction : Source.Problem ≤₀ Problem :=
  ⟨Rectangles.encode,Rectangles.encode_pr.to_comp,correct⟩

theorem hard (source : LeanWang.CoREHard Source.Problem) : LeanWang.CoREHard Problem :=
  fun p hp => (source p hp).trans reduction

theorem undecidable (encode : Problem ≤₀ Numerical.Problem)
    (source : LeanWang.CoREHard Source.Problem) : ¬ ComputablePred Tiles :=
  Numerical.undecidable_of_source (reduction.trans encode) source

end QuarterTurns.Circuit
