# Quarter-turn tiling in Lean

This is a partial formalization of [the research draft](quarter-turns.pdf).
Lean checks the co-RE upper bound and the mathematical reduction from
finite quotient tests with a bar partition to a single centrally symmetric
tile. The latter is an existence theorem. A computable reduction from
periodic straight-tromino completion and the aperiodicity corollary are
still open in this development.

## Main statements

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
It prints the conditional undecidability theorem and the fields of the
missing compiler. An axiom check does not discharge theorem hypotheses.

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

## Missing construction

The precise boundary is the structure Compiler in
[Compiler.lean](QuarterTurns/Compiler.lean). There is no inhabitant
constructed in this project. The following work is needed to supply one.

1. For each prefill, specify the complete list of primes, channels and
   offsets. Prove that the local tests and seed permutations work on a
   single graph at every required phase and rotation. Instantiate the
   vertex constructions, including the default values, run tests and
   recovery of the prescribed pattern. The individual lemmas above do
   not yet supply these witnesses.
2. Prove computability of the resulting finite mask and spacing on every
   source input, including rank-deficient or overlapping prefills.
   Batch.plan uses classical choices, including the difference cover.
   The finite existence proof does not implement a computable search.
3. Instantiate Compiler and apply the source hardness theorem
   LeanTrominoes.CompletionPattern.IBricks.iCompletion_coREHard from
   [the pinned upstream revision](https://github.com/edemaine/lean-trominoes/blob/6d5b36c15cec6cb18d30137b7f1c7fb92ea24332/LeanTrominoes/Tiling/Completion/CompletionIHardness.lean).
   The default build leaves this source theorem as an explicit premise.
4. For the aperiodicity corollary, carry periods from the respecting
   bar planes through the final coordinate changes and reinsertion of
   prescribed bars, and connect to the upstream aperiodic instance.
