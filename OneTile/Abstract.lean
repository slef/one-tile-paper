import Mathlib.Computability.Halting
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanWang.CoRE
import OneTile.AbstractBridge

/-!
# Tiling the Plane with One Tile

A *prototile* is a finite list of points in `ℤ²` (representing a polyomino,
not required to be connected). A prototile *tiles `ℤ²`* using a set of
permitted motions if `ℤ²` can be partitioned into copies of it placed by those
motions.

We show that deciding whether a single prototile tiles `ℤ²` by translations
and quarter-turns — with or without lattice reflections — is co-RE-complete,
even when restricted to centrally symmetric prototiles. As a consequence,
there exists a centrally symmetric prototile that tiles `ℤ²` using only
translations and quarter-turns, yet admits no doubly periodic tiling even
when lattice reflections are allowed.

For the solid body in `ℝ²` (the union of unit squares), we show that deciding
tilability of a centrally symmetric prototile is co-RE-hard (and hence
undecidable) for any set of Euclidean motions containing all compositions of
integer translations and quarter-turns — in particular, for arbitrary
translations and rotations, with or without reflections.

To check whether the formalization proves the intended main results, the
reader only needs to check the definitions and theorem statements in this
file; Lean verifies the proofs through `OneTile.AbstractBridge` and the rest
of the project. The definitions and statements here reference only this
module, Mathlib, and `LeanWang.CoRE`.
-/

namespace OneTile.Abstract

/-- A point of the integer lattice `ℤ²`. -/
abbrev Point := ℤ × ℤ

/-- A prototile: a finite set of points in `ℤ²`, given as a list for
algorithmic processing. Duplicates do not change tilability or symmetry. -/
abbrev Prototile := List Point

/-! ### Tiling `ℤ²` by translations, quarter-turns, and optional reflections -/

/-- A counterclockwise quarter-turn about the origin. -/
def J (p : Point) : Point := (-p.2, p.1)

/-- Reflection across the y-axis. -/
def mirror (p : Point) : Point := (-p.1, p.2)

/-- The four rotations of the square lattice about the origin. -/
def rotations : Set (Point → Point) := {id, J, -id, -J}

/-- A rotation followed by a lattice translation. -/
def latticeQuarterTurns : Set (Point → Point) :=
  {(fun p => t + r p) | (t : Point) (r ∈ rotations)}

/-- Allowing a reflection as well gives all the lattice isometries. -/
def latticeIsometries : Set (Point → Point) :=
  latticeQuarterTurns ∪ {mirror ∘ f | f ∈ latticeQuarterTurns}

/-- A set `T` of maps tiles `ℤ²` with `P` using motions from `motions` if
every map belongs to `motions` and every point `z ∈ ℤ²` is covered by
exactly one placed copy `f(P)` with `f ∈ T`. -/
def IsLatticeTiling (P : Prototile) (motions : Set (Point → Point))
    (T : Set (Point → Point)) : Prop :=
  T ⊆ motions ∧ ∀ z : Point, ∃! f ∈ T, ∃ p ∈ P, f p = z

/-- `P` tiles `ℤ²` using motions from `motions`. -/
def Tiles (P : Prototile) (motions : Set (Point → Point)) : Prop :=
  ∃ T, IsLatticeTiling P motions T

/-- **Main theorem.** Deciding whether a single prototile tiles `ℤ²` by
translations and quarter-turns (with or without lattice reflections) is
co-RE-complete: the non-tilers are recursively enumerable, and every co-RE
problem computably many-one reduces to it. -/
theorem tiling_coRE_complete (motions : Set (Point → Point))
    (hm : motions ∈ ({latticeQuarterTurns, latticeIsometries} : Set _)) :
    LeanWang.CoREComplete fun P : Prototile => Tiles P motions :=
  AbstractBridge.tiling_coRE_complete motions hm

/-- **Corollary.** No algorithm decides whether a single prototile tiles `ℤ²`
by translations and quarter-turns (with or without lattice reflections).
(Relies only on Mathlib's `ComputablePred`, no `LeanWang`.) -/
theorem tiling_undecidable (motions : Set (Point → Point))
    (hm : motions ∈ ({latticeQuarterTurns, latticeIsometries} : Set _)) :
    ¬ ComputablePred fun P : Prototile => Tiles P motions :=
  AbstractBridge.tiling_undecidable motions hm

/-! ### Central symmetry and aperiodicity -/

/-- `P` is centrally symmetric: invariant under `180°` rotation about some
point `(c.1 / 2, c.2 / 2)` (a lattice point, edge midpoint, or square center). -/
def CentrallySymmetric (P : Prototile) : Prop :=
  ∃ c : Point, ∀ p : Point, c - p ∈ P ↔ p ∈ P

/-- `P` admits a doubly periodic tiling of `ℤ²` using motions from `motions`:
a tiling `T` invariant under translation by two linearly independent vectors
`u, v ∈ ℤ²` (`u.1 * v.2 - u.2 * v.1 ≠ 0`). -/
def DoublyPeriodic (P : Prototile) (motions : Set (Point → Point)) : Prop :=
  ∃ T u v, IsLatticeTiling P motions T ∧
    (∀ f, (fun p => f p + u) ∈ T ↔ f ∈ T) ∧
    (∀ f, (fun p => f p + v) ∈ T ↔ f ∈ T) ∧
    u.1 * v.2 - u.2 * v.1 ≠ 0

/-- **Theorem.** The same co-RE-completeness holds even when restricted to
centrally symmetric prototiles. -/
theorem central_tiling_coRE_complete (motions : Set (Point → Point))
    (hm : motions ∈ ({latticeQuarterTurns, latticeIsometries} : Set _)) :
    LeanWang.CoREComplete fun P : Prototile =>
      CentrallySymmetric P ∧ Tiles P motions :=
  AbstractBridge.central_tiling_coRE_complete motions hm

/-- **Corollary.** No algorithm decides whether a centrally symmetric prototile
tiles `ℤ²` by translations and quarter-turns (with or without reflections). -/
theorem central_tiling_undecidable (motions : Set (Point → Point))
    (hm : motions ∈ ({latticeQuarterTurns, latticeIsometries} : Set _)) :
    ¬ ComputablePred fun P : Prototile =>
      CentrallySymmetric P ∧ Tiles P motions :=
  AbstractBridge.central_tiling_undecidable motions hm

/-- **Corollary.** There exists a centrally symmetric prototile (automatically
nonempty since it tiles) that tiles `ℤ²` using only translations and
quarter-turns, yet admits no doubly periodic tiling even when lattice
reflections are allowed. -/
theorem aperiodic_tile :
    ∃ P : Prototile, CentrallySymmetric P ∧ Tiles P latticeQuarterTurns ∧
      ¬ DoublyPeriodic P latticeIsometries :=
  AbstractBridge.aperiodic_tile

/-! ### Tiling `ℝ²` by Euclidean motions -/

/-- A point of Euclidean `ℝ²`: two real coordinates with the usual Euclidean
norm. Coordinates are written `x 0` and `x 1`. -/
abbrev RealPoint := EuclideanSpace ℝ (Fin 2)

/-- The solid body of a prototile: the union of the unit squares
`[p.1, p.1 + 1] × [p.2, p.2 + 1]` for `p ∈ P`. -/
def Solid (P : Prototile) : Set RealPoint :=
  {x | ∃ p ∈ P, (p.1 : ℝ) ≤ x 0 ∧ x 0 ≤ p.1 + 1 ∧ (p.2 : ℝ) ≤ x 1 ∧ x 1 ≤ p.2 + 1}

/-- A Euclidean motion: an affine isometry of `ℝ²`, including arbitrary real
rotations and translations and optionally a reflection. The notation
`RealPoint ≃ᵃⁱ[ℝ] RealPoint` means Mathlib's `AffineIsometryEquiv` over `ℝ`. -/
abbrev Motion := RealPoint ≃ᵃⁱ[ℝ] RealPoint

/-- The inclusion of the integer lattice in the Euclidean plane. -/
def embed (p : Point) : RealPoint := !₂[p.1, p.2]

/-- Euclidean motions whose restriction to the lattice is a rotation
by a multiple of 90° followed by a lattice translation. -/
def latticeRotations : Set Motion :=
  {f | ∃ g ∈ latticeQuarterTurns, ∀ p, f (embed p) = embed (g p)}

/-- The solid body of `P` tiles `ℝ²` using motions from the given set, with
almost-everywhere unique coverage. `T ⊆ motions` requires every placed copy
to use a permitted motion; `∃! f ∈ T` means exactly one motion in `T` covers `x`.
The image notation `f '' Solid P` means `{f x | x ∈ Solid P}`,
the solid after applying `f`. -/
def RealTiles (P : Prototile) (motions : Set Motion) : Prop :=
  ∃ T ⊆ motions, ∀ᵐ x ∂MeasureTheory.volume,
    ∃! f ∈ T, x ∈ f '' Solid P

/-- **Theorem.** It is co-RE-hard to decide whether the solid body of a
centrally symmetric prototile tiles `ℝ²` for any set of Euclidean motions
containing all compositions of integer translations and quarter-turns. In
particular, this covers arbitrary translations and rotations
(`{f | f.linear.det = 1}`) as well as all Euclidean motions (`Set.univ`).
Because `CentrallySymmetric` is decidable (and `[]` never tiles), co-RE-hardness
also follows for unrestricted prototiles. -/
theorem real_tiling_coRE_hard (motions : Set Motion)
    (hm : latticeRotations ⊆ motions) :
    LeanWang.CoREHard fun P : Prototile =>
      CentrallySymmetric P ∧ RealTiles P motions :=
  AbstractBridge.central_real_tiling_coRE_hard motions hm

/-- **Corollary.** No algorithm decides whether a centrally symmetric prototile
tiles `ℝ²` for any set of Euclidean motions containing all compositions of
integer translations and quarter-turns (and hence likewise for unrestricted
prototiles). -/
theorem real_tiling_undecidable (motions : Set Motion)
    (hm : latticeRotations ⊆ motions) :
    ¬ ComputablePred fun P : Prototile =>
      CentrallySymmetric P ∧ RealTiles P motions :=
  AbstractBridge.central_real_tiling_undecidable motions hm

end OneTile.Abstract
