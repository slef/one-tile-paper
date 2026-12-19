# Quarter-turn tiling in Lean

This is a partial formalization of [the research draft](quarter-turns.pdf).
Lean checks the co-RE upper bound and the first and last computable
many-one reductions in the proposed proof. **Undecidability and the
aperiodicity corollary remain open in this development.**

| From | To | Lean status |
| --- | --- | --- |
| Periodic straight-tromino completion | Bar tilings respecting periodic rectangles | Proved |
| Bar tilings respecting periodic rectangles | Simultaneous quotient tests with a bar partition | Open |
| Simultaneous quotient tests with a bar partition | One centrally symmetric lattice tile with quarter-turns | Proved |

## Main statements

* [Rectangles.reduction](QuarterTurns/Rectangles.lean) proves
  `Source.Problem ≤₀ Rectangles.Problem`. A rectangle is a product of
  two sets of residues read from the projections of a list of points.
  A solution tiles the plane by straight trominoes, with each rectangle
  membership bit constant on each tile. The input period must be at
  least six and divisible by three.
* [Numerical.reduction](QuarterTurns/ReductionMap.lean) proves
  `Numerical.Problem ≤₀ Tiles`. The input is a modulus m, a bar spacing d,
  and a nonempty list of tests given by lists of integer points. Positive
  m and d and nonempty tests are required. A solution is a subset of
  (ℤ/mℤ)² that exactly complements each test in all four orientations
  and whose inverse image in ℤ² can be partitioned into three-point
  bars of spacing d. Only the quotient tests are finite. The bar partition
  need not be periodic.
* `Numerical.output_comp`, `output_correct` and `output_shape` apply on
  **all** inputs. The output is nonempty and centrally symmetric about
  (1/2,1/2). Invalid input maps to the output of a fixed inconsistent
  pair of tests. The singleton demands the whole quotient, which makes the
  two-point test impossible.
* [Queries.Program.windows](QuarterTurns/Queries.lean) connects a computable
  membership predicate for a family including the basic test to the
  corresponding window records and respecting bar tilings. Its periodic
  version uses [Numerical.periodic_windows](QuarterTurns/Preserve.lean)
  to recover the same square period on all bar planes.
* [PositionSeed.PairData.tests_exact](QuarterTurns/PositionTests.lean)
  checks all twelve combinations of three tests and four turns on one
  pair of position channels. The same three finite sets of offsets work for
  each choice of activity pattern. The witness graph can change with the
  pattern and is shared by all twelve equations.
* [Rectangles.undecidable](QuarterTurns/Rectangles.lean) displays both
  outstanding hypotheses, the middle reduction and the upstream hardness
  theorem.

### Geometric statements

* [Batch.combine](QuarterTurns/Combine.lean) starts with a finite quotient
  of the lattice compatible with a quarter-turn, a nonempty family of
  nonempty finite tests and a positive bar spacing. It constructs a
  nonempty centrally symmetric tile. The tile tiles if and only if one
  subset of the quotient passes every rotation of every test and its
  inverse image admits a bar partition.
* [Periodic.combine](QuarterTurns/Periodic.lean) preserves a common square
  period in the reverse direction. Periodic.square_period obtains such a
  period from any two independent periods.
* [Layers.Layer.one_tile](QuarterTurns/BasicTest.lean) incorporates the
  basic window test. In this statement the bar requirement is expressed
  by ordinary bar tilings respecting the records on each plane.
* [Graph.tile_of_bijections](QuarterTurns/Graph.lean) gives a sufficient
  condition for a proposed record graph to yield a tiling. The extra
  tests' bijections and the respecting bar tilings are explicit hypotheses.

## Reproduce the checks

The project pins Lean 4.35.0 and the dependency revisions in
[lake-manifest.json](lake-manifest.json). From the repository root run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The cache command is for a fresh mathlib checkout. The default build
imports the source problem definitions and the upstream co-RE machinery.
It does not build the entire lean-trominoes library. Some imports emit
module-system warnings under this Lean release.

[Audit.lean](Audit.lean) checks every theorem declaration in the imported
QuarterTurns modules, including generated helpers. It fails on local
axioms or dependencies outside propext, Classical.choice and Quot.sound.
It prints the numerical reduction, the conditional undecidability theorem
and the earlier geometric compiler interface. An axiom check does not discharge theorem hypotheses.

## From finite existence to computability

The [translation tiling project](https://github.com/edemaine/translation-tiling-paper)
suggested two useful proof techniques. Its
[computable search](https://github.com/edemaine/translation-tiling-paper/blob/f2c0c1f49f0c06846275267b71046ef7662582a4/lean/TranslationTiling/Proofs/ComputableSearch.lean)
and [parameter selection](https://github.com/edemaine/translation-tiling-paper/blob/f2c0c1f49f0c06846275267b71046ef7662582a4/lean/TranslationTiling/FiniteCompiler/Effective/ParameterSelection.lean)
separate existence from finding a verifiable witness. Its
[shared seed inversion](https://github.com/edemaine/translation-tiling-paper/blob/f2c0c1f49f0c06846275267b71046ef7662582a4/lean/TranslationTiling/FiniteCompiler/SharedSeedInverse.lean)
uses a common permutation for two tests. The proofs here are local and
add no dependency on that project.

* [Certificate](QuarterTurns/Certificate.lean) encodes a side length
  and labelled representatives as ordinary lists. A finite check covers
  all residue classes, consistency, rotation and the difference conditions.
  [Search](QuarterTurns/Search.lean) proves that check primitive recursive
  and applies computable search to the counting existence theorem.
  [Emit](QuarterTurns/Emit.lean) proves correctness for every accepted
  certificate.
* [Numerical](QuarterTurns/Numerical.lean) separates the offsets and
  adds shifted copies for the two generators of the kernel.
  [Effective](QuarterTurns/Effective.lean) uses these to force periodicity
  of the occupied set, and proves computability and correctness of the
  assembled tile. [Normalize](QuarterTurns/Normalize.lean) allows
  repeated points, any representatives and any presentation of the
  square quotient.
* [Parameters](QuarterTurns/Parameters.lean) supplies a computable
  increasing prime sequence. Each new prime is 1 modulo four times
  the product of earlier primes and is large enough for the line and
  block partitions. This is separate from the search for representatives.
* These are proofs of total computability in Lean. The exhaustive
  certificate search and prime bounds are impractical for producing
  large example tiles.

## Checked results

The namespace is QuarterTurns. [QuarterTurns.lean](QuarterTurns.lean)
imports the development.

* [Problem](QuarterTurns/Problem.lean) defines Tiles by exact coverage of
  the integer lattice with four rotations of a list of cells. Repeated
  cells have no effect and the empty list is rejected. The theorem
  tiles_coRE proves co-RE membership by a primitive-recursive encoding into
  the upstream periodic subspace tiling problem.
* [Geometry](QuarterTurns/Geometry.lean) proves that a mask invariant under
  rotation about (1/2,1/2) gives a centrally symmetric triple. Its four
  rotations reduce to two translations-only shapes. The triple constructor
  is primitive recursive.
* [Lift](QuarterTurns/Lift.lean), [Packing](QuarterTurns/Packing.lean),
  [Square](QuarterTurns/Square.lean), [Assembly](QuarterTurns/Assembly.lean)
  and [Reduction](QuarterTurns/Reduction.lean) prove the equivalence in
  Section 1 given finite representative and lift data. The proof uses
  finite telescoping sums and compactness to remove holes. It works for
  infinite tilings without a periodicity hypothesis.
  [Compiler](QuarterTurns/Compiler.lean) packages the data as Plan.
  Plan.correct proves that the assembled tile tiles exactly when the
  finite quotient admits a solution whose inverse image has a bar partition.
* [Overwrite](QuarterTurns/Overwrite.lean), [Orbit](QuarterTurns/Orbit.lean),
  [Candidates](QuarterTurns/Candidates.lean) and
  [Representatives](QuarterTurns/Representatives.lean) prove existence
  of the equivariant difference cover by finite counting. Parity picks
  a representative of each orbit. For each missing label and difference
  we can repair two disjoint pairs, recording four old values. Their
  locations are recoverable from the repaired assignment. If every
  assignment failed, this would inject a larger finite set into a smaller
  one. The bound on the grid size is generous.
* [Spread](QuarterTurns/Spread.lean) generates the kernel using vectors
  bounded by the order of the quotient. A common dilation preserves the
  projection and keeps bar sums direct after any single-entry move.
  [Combine](QuarterTurns/Combine.lean) constructs the Plan for a Batch.
  [Periodic](QuarterTurns/Periodic.lean) uses a hole-free patch the size
  of a period cell to decode the original periodic packing.
* [Read](QuarterTurns/Read.lean) proves both directions of the bar-plane
  correspondence. [Layers](QuarterTurns/Layers.lean) constructs the chart
  by taking CRT products of layers and using the basic test to read a unique
  record at each position. [Factors](QuarterTurns/Factors.lean) supplies
  the ordinary, position and auxiliary squares with the scaled steps.
  [Eigen](QuarterTurns/Eigen.lean) constructs the eigenbasis and lifts
  the square root of minus one to the prime-square modulus.
* [Rotation](QuarterTurns/Rotation.lean) rotates a witness while preserving
  the equations and any square period. [Stable](QuarterTurns/Stable.lean)
  proves that for the indicated layers and their coprime products the
  rotated basic tests follow from the unrotated one.
  [Shear](QuarterTurns/Shear.lean) and [Graph](QuarterTurns/Graph.lean)
  prove exact coverage of the basic windows for a graph with both
  position squares, and reduce the other tests to bijectivity.
* [Channel](QuarterTurns/Channel.lean) derives the invariance and exclusion
  equations for a monitored direct factor of the quotient. Exclusion uses
  independence of the monitored outputs under the designated input shifts.
  [Address](QuarterTurns/Address.lean) checks the four-edge paths, uniqueness
  of the assigned lines and transmission of a bit around a cycle.
* [Frame](QuarterTurns/Frame.lean) checks the exclusion cycle, the existence
  of an active axis for a nonconstant frame, and the inactive perpendicular
  direction for the sum frame. [Symbol](QuarterTurns/Symbol.lean) proves
  symbol uniqueness, simultaneous separation, address bijectivity and the
  implication-cycle argument.
* [Activity](QuarterTurns/Activity.lean) proves the histogram obstruction
  by parity descent. Modulo two the convolution at x is the total minus
  the entry at x. Constant convolution therefore makes all differences
  even. Subtract a constant and halve, then repeat. Applying this twice
  to the two factors gives the required vanishing of mixed differences.
* [Clock](QuarterTurns/Clock.lean) constructs the clock using one
  nonsquare multiplier per field. It proves existence for odd finite
  fields of size greater than five, verifies both relative signs and
  the multiplicities, and forces activity from uniform counts.
  [Slots](QuarterTurns/Slots.lean) proves the block-size arithmetic
  and bijectivity of the shared permutation.
* [Blocks](QuarterTurns/Blocks.lean), [Position](QuarterTurns/Position.lean)
  and [Window](QuarterTurns/Window.lean) verify block inversion, both even
  and odd position batches, sliding-window phase independence and the
  reverse activity test under the stated local record hypotheses.
* [Seed](QuarterTurns/Seed.lean) proves the common permutation and
  inversion rules for two seeds. [RotatedClock](QuarterTurns/RotatedClock.lean)
  identifies the physical rotations in eigenbasis coordinates.
  [PositionSeed](QuarterTurns/PositionSeed.lean) and
  [PositionEquation](QuarterTurns/PositionEquation.lean) check the basic
  test and the four turns of a position test on one fixed graph with
  the clock, both private digits and the free high offset.
* [SharedPosition](QuarterTurns/SharedPosition.lean) and
  [SharedTurns](QuarterTurns/SharedTurns.lean) put two such seeds on
  a single position square. The untested channel's inputs are recoverable
  from the target. Its free offsets absorb the remaining outputs.
  [Patterns](QuarterTurns/Patterns.lean) realizes the three cases in the
  draft. Both seeds can be active everywhere, their active sets can be
  nonempty and disjoint, or one can be active only at a prescribed point
  with the other active everywhere. [PositionPair](QuarterTurns/PositionPair.lean)
  supplies all choices from any seven increasing indices of the prime
  sequence. This proves existence of the local layouts. It does not yet
  compute the membership predicate for a full system of channels.
* [Runs](QuarterTurns/Runs.lean) proves that a nonconstant column with a
  period prime to three forces a horizontal bar through it, and gives
  the selected-triple consequence. [Order](QuarterTurns/Order.lean)
  recovers both affine coordinates with a common sign from the two
  families of run tests.
* [Source](QuarterTurns/Source.lean) connects centred bars to
  LeanTrominoes.PeriodicTrominoPrefill.planeProblem .I. Theorem
  common_vertex gives the final colouring equivalence for a legal
  prefill when the free cells form a single distinguished class and
  each prescribed footprint is monochromatic.
* [Legality](QuarterTurns/Legality.lean) proves a primitive-recursive
  test for full rank and compatibility. Two prescribed tiles can overlap
  only at a relative shift equal to the difference of two motif cells.
  Check whether that shift belongs to the period lattice and, if so,
  whether the shifted footprints agree wherever they meet. This accepts
  duplicate descriptions.
* [Rectangles](QuarterTurns/Rectangles.lean) chooses six times the absolute
  determinant as a square period. It enumerates translated motif bars
  using both lattice coefficients modulo that period. Each orbit is the
  product of its projections because one coordinate is constant. The
  all-zero class consists exactly of the free cells, and legality forces
  every bit to be constant along a prescribed bar. Invalid inputs map
  to a period-zero instance. The encoding and the bit predicate are
  primitive recursive.

## Missing construction

The remaining local goal is `Rectangles.Problem ≤₀ Numerical.Problem`.
It suffices to generate the numerical data for each rectangle list and
prove equivalence. The general [Compiler](QuarterTurns/Compiler.lean) interface
is still available. A proof via the numerical reduction bypasses its
classical choices of representatives and lifts.

1. Assemble the full list of channels, seed prescriptions, symbols,
   defaults, offsets and run tests on one graph. Prove simultaneous
   correctness at every phase and rotation. Use the recovered coordinates
   to decode a bar tiling respecting the full rectangle membership vector.
2. Prove computability of the input parameters and test memberships
   for that family. Invalid rectangle periods can use
   `Numerical.impossible`. The numerical compiler handles the subsequent
   search and tile assembly.
3. Apply the source hardness theorem
   LeanTrominoes.CompletionPattern.IBricks.iCompletion_coREHard from
   [the pinned upstream revision](https://github.com/edemaine/lean-trominoes/blob/6d5b36c15cec6cb18d30137b7f1c7fb92ea24332/LeanTrominoes/Tiling/Completion/CompletionIHardness.lean).
   The default build leaves this source theorem as an explicit premise.
4. For the aperiodicity corollary, carry periods from the respecting
   bar planes through the final coordinate changes and reinsertion of
   prescribed bars, and connect to the upstream aperiodic instance.
