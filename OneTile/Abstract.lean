import Mathlib.Computability.Halting
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Defs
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
translations and quarter-turns, yet admits no fully periodic tiling even
when lattice reflections are allowed.

For the solid body in `ℝ²` (the union of unit squares), we show that deciding
tileability of a centrally symmetric prototile is co-RE-hard (and hence
undecidable) for any set of Euclidean motions containing all compositions of
integer translations and quarter-turns, and co-RE-complete whenever the set of
motions is also closed under arbitrary real translations — in particular, for
arbitrary translations and rotations, with or without reflections. Moreover,
there exists a centrally symmetric prototile that tiles `ℤ²` and `ℝ²` by
lattice translations and quarter-turns, yet admits no fully periodic tiling of
`ℤ²` or `ℝ²` even under arbitrary Euclidean motions (including reflections).

To check whether the formalization proves the intended main results, the
reader only needs to check the definitions and theorem statements in this
file; Lean verifies the proofs through `OneTile.AbstractBridge` and the rest
of the project. The definitions and statements here reference only this
module, Mathlib, and `LeanWang.CoRE`.
-/

namespace OneTile.Abstract

/-- A point of the integer lattice `ℤ²`. -/
abbrev Point := ℤ × ℤ

/-- A prototile: a finite list of points in `ℤ²` (given as a list for
algorithmic input; order and repetitions are immaterial, and disconnected sets
and the empty list are allowed). -/
abbrev Prototile := List Point

/-! ### Tiling `ℤ²` by lattice rigid motions and isometries -/

/-- A counterclockwise 90° rotation about the origin, `(x, y) ↦ (-y, x)`. -/
def quarterTurn : Point → Point := fun (x, y) => (-y, x)

/-- Reflection across the `y`-axis, `(x, y) ↦ (-x, y)`. -/
def mirror : Point → Point := fun (x, y) => (-x, y)

/-- Lattice rigid motions: any number `k ∈ ℕ` of quarter-turns followed by a
lattice translation by a vector `v ∈ ℤ²`. Here `quarterTurn^[k]` denotes
`k`-fold iteration, `(v + ·)` denotes translation by `v`, and `f ∘ g` denotes
function composition (applying `g` first, then `f`). -/
def latticeRigidMotions : Set (Point → Point) :=
  {(v + ·) ∘ quarterTurn^[k] | (v : Point) (k : ℕ)}

/-- Lattice isometries: lattice rigid motions, optionally followed by `mirror`. -/
def latticeIsometries : Set (Point → Point) :=
  latticeRigidMotions ∪ {mirror ∘ f | f ∈ latticeRigidMotions}

/-- All placements (tiles, as subsets of `ℤ²`) of `P` via motions in `motions`. -/
def Placements (P : Prototile) (motions : Set (Point → Point)) : Set (Set Point) :=
  {{f p | p ∈ P} | f ∈ motions}

/-- A tiling of `ℤ²` is a set `𝒯` of tiles that partition `ℤ²`: every point
`z ∈ ℤ²` belongs to a unique tile `T ∈ 𝒯`. -/
def IsTiling (𝒯 : Set (Set Point)) : Prop :=
  ∀ z : Point, ∃! T ∈ 𝒯, z ∈ T

/-- Prototile `P` tiles `ℤ²` using motions from `motions`. -/
def Tiles (P : Prototile) (motions : Set (Point → Point)) : Prop :=
  ∃ 𝒯 ⊆ Placements P motions, IsTiling 𝒯

/-- **Main theorem.** Deciding whether a single prototile tiles `ℤ²` by
translations and quarter-turns (with or without lattice reflections) is
co-RE-complete: the non-tilers are recursively enumerable, and every co-RE
problem computably many-one reduces to it. -/
theorem tiling_coRE_complete (motions : Set (Point → Point))
    (hm : motions = latticeRigidMotions ∨ motions = latticeIsometries) :
    LeanWang.CoREComplete fun P : Prototile => Tiles P motions :=
  AbstractBridge.tiling_coRE_complete motions hm

/-- **Corollary.** No algorithm decides whether a single prototile tiles `ℤ²`
by translations and quarter-turns (with or without lattice reflections).
(Relies only on Mathlib's `ComputablePred`, no `LeanWang`.) -/
theorem tiling_undecidable (motions : Set (Point → Point))
    (hm : motions = latticeRigidMotions ∨ motions = latticeIsometries) :
    ¬ ComputablePred fun P : Prototile => Tiles P motions :=
  AbstractBridge.tiling_undecidable motions hm

/-! ### Central symmetry and aperiodicity -/

/-- `P` is centrally symmetric: invariant under `180°` rotation about some
point `(c.1 / 2, c.2 / 2)` (a lattice point, edge midpoint, or square center). -/
def CentrallySymmetric (P : Prototile) : Prop :=
  ∃ c : Point, ∀ p : Point, c - p ∈ P ↔ p ∈ P

/-- `v ∈ ℤ²` is a translational period of a tiling `𝒯` if translating tiles by
`v` preserves `𝒯`. -/
def IsPeriod (𝒯 : Set (Set Point)) (v : Point) : Prop :=
  ∀ T, T ∈ 𝒯 ↔ {p + v | p ∈ T} ∈ 𝒯

/-- A tiling `𝒯` of `ℤ²` is fully periodic if it has two linearly independent
periods `u, v ∈ ℤ²`. -/
def FullyPeriodic (𝒯 : Set (Set Point)) : Prop :=
  ∃ u v, LinearIndependent ℤ ![u, v] ∧ IsPeriod 𝒯 u ∧ IsPeriod 𝒯 v

/-- **Theorem.** The same co-RE-completeness holds even when restricted to
centrally symmetric prototiles. -/
theorem central_tiling_coRE_complete (motions : Set (Point → Point))
    (hm : motions = latticeRigidMotions ∨ motions = latticeIsometries) :
    LeanWang.CoREComplete fun P : Prototile =>
      CentrallySymmetric P ∧ Tiles P motions :=
  AbstractBridge.central_tiling_coRE_complete motions hm

/-- **Corollary.** No algorithm decides whether a centrally symmetric prototile
tiles `ℤ²` by translations and quarter-turns (with or without reflections). -/
theorem central_tiling_undecidable (motions : Set (Point → Point))
    (hm : motions = latticeRigidMotions ∨ motions = latticeIsometries) :
    ¬ ComputablePred fun P : Prototile =>
      CentrallySymmetric P ∧ Tiles P motions :=
  AbstractBridge.central_tiling_undecidable motions hm

/-- **Corollary.** There exists a centrally symmetric prototile (automatically
nonempty because it tiles) that tiles `ℤ²` using only translations and
quarter-turns, yet admits no fully periodic tiling even when lattice
reflections are allowed. -/
theorem aperiodic_tile :
    ∃ P : Prototile, CentrallySymmetric P ∧ Tiles P latticeRigidMotions ∧
      ∀ 𝒯 ⊆ Placements P latticeIsometries, IsTiling 𝒯 → ¬ FullyPeriodic 𝒯 :=
  AbstractBridge.aperiodic_tile

/-! ### Tiling `ℝ²` by Euclidean motions -/

/-- A point of Euclidean `ℝ²`: two real coordinates with the usual Euclidean
norm. Coordinates are written `q 0` and `q 1`. -/
abbrev RealPoint := EuclideanSpace ℝ (Fin 2)

/-- The solid body of a prototile: the union of the unit squares
`[p.1, p.1 + 1] × [p.2, p.2 + 1]` for `p ∈ P`. -/
def Solid (P : Prototile) : Set RealPoint :=
  {q | ∃ p ∈ P, (p.1 : ℝ) ≤ q 0 ∧ q 0 ≤ p.1 + 1 ∧ (p.2 : ℝ) ≤ q 1 ∧ q 1 ≤ p.2 + 1}

/-- A Euclidean motion: an affine isometry of `ℝ²`, including arbitrary real
rotations and translations and optionally a reflection. The notation
`RealPoint ≃ᵃⁱ[ℝ] RealPoint` means Mathlib's `AffineIsometryEquiv` over `ℝ`. -/
abbrev Motion := RealPoint ≃ᵃⁱ[ℝ] RealPoint

/-- The inclusion of the integer lattice in the Euclidean plane. -/
def embed : Point → RealPoint := fun (x, y) => !₂[x, y]

/-- Real lattice rigid motions: Euclidean motions that agree on `ℤ²` with a
lattice rigid motion. -/
def realLatticeRigidMotions : Set Motion :=
  {f | ∃ g ∈ latticeRigidMotions, ∀ p, f (embed p) = embed (g p)}

/-- All placements (tiles, as subsets of `ℝ²`) of `Solid P` via `motions`. -/
def RealPlacements (P : Prototile) (motions : Set Motion) : Set (Set RealPoint) :=
  {{f p | p ∈ Solid P} | f ∈ motions}

/-- A tiling of `ℝ²` is a set `𝒯` of tiles such that Lebesgue-almost every
point `p ∈ ℝ²` belongs to a unique tile `T ∈ 𝒯`. -/
def IsRealTiling (𝒯 : Set (Set RealPoint)) : Prop :=
  ∀ᵐ p ∂MeasureTheory.volume, ∃! T ∈ 𝒯, p ∈ T

/-- The solid body of `P` tiles `ℝ²` using motions from `motions`. -/
def RealTiles (P : Prototile) (motions : Set Motion) : Prop :=
  ∃ 𝒯 ⊆ RealPlacements P motions, IsRealTiling 𝒯

/-- `v ∈ ℝ²` is a translational period of a real tiling `𝒯` if translating
tiles by `v` preserves `𝒯`. -/
def IsRealPeriod (𝒯 : Set (Set RealPoint)) (v : RealPoint) : Prop :=
  ∀ T, T ∈ 𝒯 ↔ {p + v | p ∈ T} ∈ 𝒯

/-- A real tiling `𝒯` of `ℝ²` is fully periodic if it has two `ℝ`-linearly
independent periods `u, v ∈ ℝ²`. -/
def RealFullyPeriodic (𝒯 : Set (Set RealPoint)) : Prop :=
  ∃ u v, LinearIndependent ℝ ![u, v] ∧ IsRealPeriod 𝒯 u ∧ IsRealPeriod 𝒯 v

/-- A set of Euclidean motions is translation-invariant if composing any motion
in the set with any real translation stays in the set. -/
def TranslationInvariant (motions : Set Motion) : Prop :=
  ∀ f ∈ motions, ∀ v : RealPoint, ∀ g : Motion, (∀ p, g p = f p + v) → g ∈ motions

/-- **Theorem.** For any translation-invariant set of Euclidean motions
containing all compositions of integer translations and quarter-turns (in
particular, all translations and rotations, with or without reflections),
deciding whether the solid body of a prototile tiles `ℝ²` is co-RE-complete. -/
theorem real_tiling_coRE_complete (motions : Set Motion)
    (hm : realLatticeRigidMotions ⊆ motions)
    (ht : TranslationInvariant motions) :
    LeanWang.CoREComplete fun P : Prototile => RealTiles P motions :=
  AbstractBridge.real_tiling_coRE_complete motions hm ht

/-- **Theorem.** The same Euclidean co-RE-completeness holds even when
restricted to centrally symmetric prototiles. -/
theorem central_real_tiling_coRE_complete (motions : Set Motion)
    (hm : realLatticeRigidMotions ⊆ motions)
    (ht : TranslationInvariant motions) :
    LeanWang.CoREComplete fun P : Prototile =>
      CentrallySymmetric P ∧ RealTiles P motions :=
  AbstractBridge.central_real_tiling_coRE_complete motions hm ht

/-- **Theorem.** It is co-RE-hard to decide whether the solid body of a
centrally symmetric prototile tiles `ℝ²` for any set of Euclidean motions
containing all compositions of integer translations and quarter-turns. In
particular, this covers arbitrary translations and rotations
(`{f | f.linear.det = 1}`) as well as all Euclidean motions (`Set.univ`).
Because `CentrallySymmetric` is decidable (and `[]` never tiles), co-RE-hardness
also follows for unrestricted prototiles. -/
theorem real_tiling_coRE_hard (motions : Set Motion)
    (hm : realLatticeRigidMotions ⊆ motions) :
    LeanWang.CoREHard fun P : Prototile =>
      CentrallySymmetric P ∧ RealTiles P motions :=
  AbstractBridge.central_real_tiling_coRE_hard motions hm

/-- **Corollary.** No algorithm decides whether a centrally symmetric prototile
tiles `ℝ²` for any set of Euclidean motions containing all compositions of
integer translations and quarter-turns (and hence likewise for unrestricted
prototiles). -/
theorem real_tiling_undecidable (motions : Set Motion)
    (hm : realLatticeRigidMotions ⊆ motions) :
    ¬ ComputablePred fun P : Prototile =>
      CentrallySymmetric P ∧ RealTiles P motions :=
  AbstractBridge.central_real_tiling_undecidable motions hm

/-- **Corollary.** There exists a centrally symmetric prototile that tiles `ℤ²`
and `ℝ²` using only lattice translations and quarter-turns, yet admits no fully
periodic tiling of `ℤ²` or `ℝ²` even under arbitrary Euclidean motions
(including reflections). -/
theorem real_aperiodic_tile :
    ∃ P : Prototile, CentrallySymmetric P ∧
      Tiles P latticeRigidMotions ∧
      RealTiles P realLatticeRigidMotions ∧
      (∀ 𝒯 ⊆ Placements P latticeIsometries, IsTiling 𝒯 → ¬ FullyPeriodic 𝒯) ∧
      (∀ 𝒯 ⊆ RealPlacements P Set.univ, IsRealTiling 𝒯 → ¬ RealFullyPeriodic 𝒯) :=
  AbstractBridge.real_aperiodic_tile

end OneTile.Abstract
