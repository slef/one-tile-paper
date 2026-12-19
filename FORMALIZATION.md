# Quarter-turn tiling in Lean

This is a partial formalization of [the research draft](quarter-turns.pdf).
Lean checks the co-RE upper bound. The hardness result remains conditional
on a compiler from periodic straight-tromino completion. The aperiodicity
claim is open in this development.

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
  Its hypotheses include the difference-cover property of the mask.
* [Read](QuarterTurns/Read.lean) proves both directions of the bar-plane
  correspondence given a transversal with the required graph property.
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

1. For each prefill, construct the finite quotient, the simultaneous test
   sets, and their rotations. Relate each group factorization to the
   local functions and windows. Prove that the local witnesses work
   together on one graph. This includes the address paths, the seed
   permutations, the CRT chart, and both directions of the vertex
   construction.
2. Build the equivariant representative system, prove the difference
   cover exists, and produce the direct lifts and rotation data required
   by Plan. The packing theorem already consumes these data.
3. Prove computability of the resulting finite mask and spacing on every
   source input, including rank-deficient or overlapping prefills. A
   noncomputable choice of certificates alone is insufficient.
4. Instantiate Compiler and apply the source hardness theorem
   LeanTrominoes.CompletionPattern.IBricks.iCompletion_coREHard from
   [the pinned upstream revision](https://github.com/edemaine/lean-trominoes/blob/6d5b36c15cec6cb18d30137b7f1c7fb92ea24332/LeanTrominoes/Tiling/Completion/CompletionIHardness.lean).
   The default build leaves this source theorem as an explicit premise.
5. For the aperiodicity corollary, track full periodicity through the
   reverse implications. Existence of an arbitrary solution does not
   by itself give a periodic solution.
