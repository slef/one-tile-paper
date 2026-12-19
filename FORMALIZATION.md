# Quarter-turn tiling in Lean

Lean proves that deciding whether one input tile tiles the integer
lattice by translations and quarter-turns is co-RE-complete. The result
also holds when reflections are allowed and when inputs are restricted
to centrally symmetric tiles. The tile is a finite list of lattice cells
and may be disconnected. The [public statements](OneTile/Abstract.lean)
include the corresponding undecidability result for the real plane.

The default build checks the computable reduction from periodic
straight-tromino completion. The full build also proves hardness of that
source problem and checks the unconditional conclusions. See the
[verification instructions](#reproduce-the-checks), the
[technical draft](slop.texlish) and the [paper overview](paper.texlish).

| From | To | Lean status |
| --- | --- | --- |
| Periodic straight-tromino completion | Circuit with comparison lines and respecting bar tilings | Proved |
| Circuit parameters | Stable quotient with bar planes, address squares and frame | Proved |
| Tiling of the compiled tile for an admissible period | Circuit solution | Proved, including selectors and run tests |
| Circuit solutions | Solutions of the full family of background tests and rules | Proved for nonzero periods |
| Supplied background tests, ordinary variables and guarded rules | Simultaneous quotient tests with a bar partition | Equivalence proved for implemented constraints |
| Circuit | Numerical instance of quotient tests and bar partition | Computable many-one reduction proved by finite certificate search |
| Simultaneous quotient tests with a bar partition | One centrally symmetric lattice tile with quarter-turns | Proved |
| Lattice quarter-turn tilings | All eight lattice orientations after four-key replacement | Proved |
| Lattice quarter-turn tilings | Almost-everywhere tilings of the real plane after the same replacement | Proved |

## Main statements

* [Abstract.tiling_undecidable](OneTile/Abstract.lean) rules out a
  computable decision procedure for a single input tile. Take
  `motions = latticeQuarterTurns` for exactly the four rotations and
  integer translations. `Abstract.tiling_coRE_complete` gives the
  complexity classification. `Abstract.aperiodic_tile` gives a centrally
  symmetric tile that tiles by quarter-turns and translations but has
  no **doubly** periodic tiling even with reflections.
* [Mask.symmetric_reduction](OneTile/MaskReduction.lean) gives a
  computable map preserving the answer on every input, including malformed
  prefills. Its output is symmetric about (1/2,1/2). The many-one
  reduction is also available as `Mask.source_tiles`. Theorems
  `Mask.complete_of_source`, `Mask.undecidable_of_source` and
  `Mask.central_of_source` take only `LeanWang.CoREHard Source.Problem`.
* [central_reduction](OneTile/Promise.lean) reduces the source problem
  to any total predicate agreeing with tilability on these nonempty
  centrally symmetric shapes. Its values on other inputs are irrelevant.
* [Circuit.reduction](OneTile/CircuitReduction.lean) proves
  `Source.Problem ≤₀ Circuit.Problem` using the primitive-recursive
  `Rectangles.encode`. The finite circuit has two coordinate vertices,
  a vertex for each coordinate test, a vertex per distinct bar orbit
  description and one common vertex. Solutions include tilings of the
  infinite plane. The circuit uses binary address coordinates.
  `Circuit.change_axes` allows other address alphabets and admissible
  position primes. [Circuit.realization](OneTile/AxisData.lean)
  supplies comparison tables on prime axes for the canonical labels.
* [Circuit.Layout.Forward.compile_circuit](OneTile/ForwardFinish.lean)
  gives a nonempty centrally symmetric lattice tile for every list of
  shapes and every period N divisible by three with N ≥ 6. The tile
  admits a tiling by translations and quarter turns if and only if the
  circuit has a solution. The proof uses
  [VertexTests.compile_full](OneTile/RunCompiler.lean) to pass
  through the concrete system `Full N l`. The construction uses
  classical choices of finite data. The theorem supplies no algorithm
  to compute a suitable tile from the input.
* [Circuit.Layout.compile](OneTile/CircuitFrame.lean) specializes
  the one-tile theorem to the quotient of a circuit with nonzero period.
  Its inputs still include the tests, symbol assignments to be allowed
  at each point, seed rules, a way to implement the extra constraints
  and a proof that every solution of the unconditional rules changes
  the frame symbol somewhere on the frame square.
* [Copies.combine](OneTile/CompiledTile.lean) gives one nonempty
  centrally symmetric tile for each instance of the labelled background
  problem described below. `Copies.one_tile` states the equivalence for
  the specific assembled tile. `Copies.numerical` applies to any lists
  representing the compiled tests. `Copies.program` takes a computable
  membership program with a proof that its answers describe those tests.
  The existence theorem alone gives no uniform algorithm.
* [Rectangles.reduction](OneTile/Rectangles.lean) proves
  `Source.Problem ≤₀ Rectangles.Problem`. A rectangle is a product of
  two sets of residues read from the projections of a list of points.
  A solution tiles the plane by straight trominoes, with each rectangle
  membership bit constant on each tile. The input period must be at
  least six and divisible by three.
* [Numerical.reduction](OneTile/ReductionMap.lean) proves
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
* [Queries.Program.windows](OneTile/Queries.lean) connects a computable
  membership predicate for a family including the basic test to the
  corresponding window records and respecting bar tilings. Its periodic
  version uses [Numerical.periodic_windows](OneTile/Preserve.lean)
  to recover the same square period on all bar planes.
* [PositionSeed.PairData.tests_exact](OneTile/PositionTests.lean)
  checks all twelve combinations of three tests and four turns on one
  pair of position channels. The same three finite sets of offsets work for
  each choice of activity pattern. The witness graph can change with the
  pattern and is shared by all twelve equations.
* [Circuit.undecidable](OneTile/CircuitReduction.lean) and
  [Periodic.central_of_circuit](OneTile/PeriodicSearch.lean) take two
  inputs, supplied by [Mask.reduction](OneTile/MaskReduction.lean) and
  [source_hard](OneTile/Hardness.lean). The periodicity argument
  requires no separate assumption about preservation of periods.

### Geometric statements

* [FourKey.euclidean](OneTile/Euclidean.lean) proves
  `Tiles s ↔ PlaneTiles allowed (replace s)` for every finite shape
  and every collection of allowed rigid motions containing the lattice
  translations and quarter-turns. The replacement is primitive recursive.
  `proper_motions` and `all_motions` give the two many-one reductions.
* [FourKey.output_correct](OneTile/PlaneOutput.lean) applies this
  construction to the numerical compiler. Its output is nonempty and
  centrally symmetric about (59/2,59/2). `FourKey.promise` states the
  conditional undecidability result even for a total algorithm required
  to be correct only on shapes with that symmetry and nonemptiness.
* [Batch.combine](OneTile/Combine.lean) starts with a finite quotient
  of the lattice compatible with a quarter-turn, a nonempty family of
  nonempty finite tests and a positive bar spacing. It constructs a
  nonempty centrally symmetric tile. The tile tiles if and only if one
  subset of the quotient passes every rotation of every test and its
  inverse image admits a bar partition.
* [Periodic.combine](OneTile/Periodic.lean) preserves a common square
  period in the reverse direction. Periodic.square_period obtains such a
  period from any two independent periods.
* [Layers.Layer.one_tile](OneTile/BasicTest.lean) incorporates the
  basic window test. In this statement the bar requirement is expressed
  by ordinary bar tilings respecting the records on each plane.
* [Graph.tile_of_bijections](OneTile/Graph.lean) gives a sufficient
  condition for a proposed record graph to yield a tiling. The extra
  tests' bijections and the respecting bar tilings are explicit hypotheses.

## Reproduce the checks

**Verification status.** Both audits passed locally at
[`fa3c5e2`](https://github.com/slef/one-tile-paper/commit/fa3c5e2a84f1ba9a220fd7d6e91739ce4fb320d6).
The default audit checked 3,866 theorem declarations across 218 modules.
The [lower-memory build](#lower-memory-source-check) checked the full
source proof using the modified dependency copies described below.
All 16 results in the full audit depend only on `propext`,
`Classical.choice` and `Quot.sound`. The audit also checked 4,229
transitive dependencies of the public statements and definitions.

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
OneTile modules, including generated helpers. It fails on local
axioms or dependencies outside propext, Classical.choice and Quot.sound.
It prints the circuit and numerical reductions, the conditional
conclusions and the hypotheses of the guarded compiler. An axiom check
does not discharge theorem hypotheses.

To check the full source proof and the self-contained formal abstract as well, run

```sh
LEAN_NUM_THREADS=1 lake build OneTile.Hardness OneTile.Abstract
lake env lean AuditHardness.lean
```

[OneTile/Abstract.lean](OneTile/Abstract.lean) states the main `ℤ²` and `ℝ²`
theorems using minimal definitions referencing only itself, Mathlib, and
`LeanWang.CoRE`. To verify that the formalization proves the intended main
results, a reader only needs to inspect the definitions and theorem statements
in [OneTile/Abstract.lean](OneTile/Abstract.lean); Lean verifies the proofs
through [OneTile/AbstractBridge.lean](OneTile/AbstractBridge.lean) and the rest
of the project.

This separate target builds the upstream reductions through Wang tiles,
periodic matching, orientation drawings and tromino completion. It can
take hours. Even one worker needs substantial memory for the finite
certificate checks. [AuditHardness.lean](AuditHardness.lean) checks the
transitive axiom dependencies of the drawing reduction, the source
theorem, all seven internal conclusions, and all seven public theorems in
[OneTile/Abstract.lean](OneTile/Abstract.lean), using the same allowed axioms
as the default audit, and verifies that no `OneTile.Abstract` definition or
statement transitively references implementation declarations in `OneTile` or
`LeanTrominoes`.

### Lower-memory source check

On Linux with a systemd user manager and cgroup v2, run
[`scripts/check_bounded.sh`](scripts/check_bounded.sh) after fetching
the dependencies and the mathlib cache. This prepares the sources,
builds the full proof, then runs the final audit. One worker has a
shared limit with Lake of 3 GiB RAM and 256 MiB swap. The CPU quota
is one core. The script checks the hard memory limits before starting.
A named scope prevents overlapping runs of this script.

```sh
bash scripts/check_bounded.sh
```

An alternative build starts with generated copies of the pinned
lean-trominoes and lean-wang sources under `.lake/straight`. [The preparation script](scripts/straight_source.py)
uses Lake's package override for this build only. The changes are listed below.

* In `CompletionIGuardedDupData`, prove that the 536 offsets are strictly
  ordered, then derive that the placements are distinct. This replaces a
  quadratic duplicate check with a check of consecutive offsets.
* Use the clause gadget's sorted-merge proofs for the four smaller
  boundary gadgets. Check their exclusion certificates in groups of up
  to twelve nodes using `TrominoFiniteListExclusion.check_of_prefix`.
* Split the first five batches of 16-node checks for the copy and
  clause gadgets into pairs. [Prefix.lean](scripts/Prefix.lean) proves
  that adjacent checks compose without changing any node's child indices.
* Use [Wiring.lean](scripts/Wiring.lean) to check groups of nodes in
  each of the nine circuits. Neighbor lookups use the full node list.
* In `CompletionSquareNetwork`, import the Boolean network directly and
  omit the theorems connecting it to geometric L-tromino bricks. The
  I-tromino proof uses only the grid operations, Boolean network and seam
  equations from this file. The I-tromino geometry remains necessary.
* Split the 10,368 checks of routes between adjacent cells in the Wang
  reduction by the eight offsets and twelve possible initial turns.
* Compare the cached envelope tables for direct clauses entry by entry.
  Checking the remaining tails includes any additional rows or columns.
* Verify the two angular bounds separately for each direct clause.
* Check variable and clause wire templates by their active slots
  and first direction. An equality proved by cases on the three slots
  accounts for every direction function. Check the interaction of each
  variable template with the local gates separately for each pair of
  endpoints. The two large proofs have no elaborator heartbeat limit.
* Check the route certificates for crossover and duplicator gates with
  a separate kernel proof for each pair of clauses. Each of the 26
  possible first crossover clauses has its own module, so Lake can
  reuse completed checks when the build is interrupted.
* For adjacent variable and clause fans in the three-dimensional
  matching reduction, check all 28 × 28 pairs of outer templates
  separately. Split the other fan separation checks by template or
  offset. Check each local gate by the number of active slots and
  selected triple or slot. In the variable core, enumerate connector
  assignments by their values on the three slots. Check clause contacts
  one template at a time. The larger enumerations run without an
  elaborator heartbeat limit, under the same process memory limits.
* Copy the definitions of `NormalizedOrientationReduction` and
  `NormalizedOrientationCoREHard` verbatim into a small module. Import
  `LeanWang.Final` directly and drop the later corollary for periodic
  regions without prefills. The proof of hardness for orientation drawings
  and its application to straight-tromino completion stay unchanged.
* Check the depth-two Robinson substitution separately for each of the
  104 parent tiles in lean-wang.
* Verify that decoding each of the 416 quarter tiles returns its
  original index. This left inverse proves the encoding injective, so
  the list of quarter tiles has no duplicates.

The preparation script leaves both dependency checkouts untouched. The
alternate build checks the same theorem statements, with the same audit
and no additional axioms allowed. On systems without the Linux resource
controls the individual commands below run the same checks without
enforcing the memory caps.

```sh
python3 scripts/straight_source.py
LEAN_NUM_THREADS=1 lake --packages=.lake/straight/packages.json build OneTile.Hardness OneTile.Abstract
lake --packages=.lake/straight/packages.json env lean AuditHardness.lean
```

## From finite existence to computability

The [translation tiling project](https://github.com/edemaine/translation-tiling-paper)
suggested two useful proof techniques. Its
[computable search](https://github.com/edemaine/translation-tiling-paper/blob/f2c0c1f49f0c06846275267b71046ef7662582a4/lean/TranslationTiling/Proofs/ComputableSearch.lean)
and [parameter selection](https://github.com/edemaine/translation-tiling-paper/blob/f2c0c1f49f0c06846275267b71046ef7662582a4/lean/TranslationTiling/FiniteCompiler/Effective/ParameterSelection.lean)
separate existence from finding a verifiable witness. Its
[shared seed inversion](https://github.com/edemaine/translation-tiling-paper/blob/f2c0c1f49f0c06846275267b71046ef7662582a4/lean/TranslationTiling/FiniteCompiler/SharedSeedInverse.lean)
uses a common permutation for two tests. The proofs here are local and
add no dependency on that project.

* [Certificate](OneTile/Certificate.lean) encodes a side length
  and labelled representatives as ordinary lists. A finite check covers
  all residue classes, consistency, rotation and the difference conditions.
  [Search](OneTile/Search.lean) proves that check primitive recursive
  and applies computable search to the counting existence theorem.
  [Emit](OneTile/Emit.lean) proves correctness for every accepted
  certificate.
* [Numerical](OneTile/Numerical.lean) separates the offsets and
  adds shifted copies for the two generators of the kernel.
  [Effective](OneTile/Effective.lean) uses these to force periodicity
  of the occupied set, and proves computability and correctness of the
  assembled tile. [Normalize](OneTile/Normalize.lean) allows
  repeated points, any representatives and any presentation of the
  square quotient.
* [Parameters](OneTile/Parameters.lean) supplies a computable
  increasing prime sequence. Each new prime is 1 modulo four times
  the product of earlier primes and is large enough for the line and
  block partitions. This is separate from the search for representatives.
* These are proofs of total computability in Lean. The exhaustive
  certificate search and prime bounds are impractical for producing
  large example tiles.

## Checked results

The namespace is OneTile. [OneTile.lean](OneTile.lean)
imports the development.

* [Problem](OneTile/Problem.lean) defines Tiles by exact coverage of
  the integer lattice with four rotations of a list of cells. Repeated
  cells have no effect and the empty list is rejected. The theorem
  tiles_coRE proves co-RE membership by a primitive-recursive encoding into
  the upstream periodic subspace tiling problem.
* [Geometry](OneTile/Geometry.lean) proves that a mask invariant under
  rotation about (1/2,1/2) gives a centrally symmetric triple. Its four
  rotations reduce to two translations-only shapes. The triple constructor
  is primitive recursive.
* [Lift](OneTile/Lift.lean), [Packing](OneTile/Packing.lean),
  [Square](OneTile/Square.lean), [Assembly](OneTile/Assembly.lean)
  and [Reduction](OneTile/Reduction.lean) prove the equivalence in
  Section 1 given finite representative and lift data. The proof uses
  finite telescoping sums and compactness to remove holes. It works for
  infinite tilings without a periodicity hypothesis.
  [Compiler](OneTile/Compiler.lean) packages the data as Plan.
  Plan.correct proves that the assembled tile tiles exactly when the
  finite quotient admits a solution whose inverse image has a bar partition.
* [Overwrite](OneTile/Overwrite.lean), [Orbit](OneTile/Orbit.lean),
  [Candidates](OneTile/Candidates.lean) and
  [Representatives](OneTile/Representatives.lean) prove existence
  of the equivariant difference cover by finite counting. Parity picks
  a representative of each orbit. For each missing label and difference
  we can repair two disjoint pairs, recording four old values. Their
  locations are recoverable from the repaired assignment. If every
  assignment failed, this would inject a larger finite set into a smaller
  one. The bound on the grid size is generous.
* [Spread](OneTile/Spread.lean) generates the kernel using vectors
  bounded by the order of the quotient. A common dilation preserves the
  projection and keeps bar sums direct after any single-entry move.
  [Combine](OneTile/Combine.lean) constructs the Plan for a Batch.
  [Periodic](OneTile/Periodic.lean) uses a hole-free patch the size
  of a period cell to decode the original periodic packing.
* [Read](OneTile/Read.lean) proves both directions of the bar-plane
  correspondence. [Layers](OneTile/Layers.lean) constructs the chart
  by taking CRT products of layers and using the basic test to read a unique
  record at each position. [Factors](OneTile/Factors.lean) supplies
  the ordinary, position and auxiliary squares with the scaled steps.
  [Eigen](OneTile/Eigen.lean) constructs the eigenbasis and lifts
  the square root of minus one to the prime-square modulus.
* [Rotation](OneTile/Rotation.lean) rotates a witness while preserving
  the equations and any square period. [Stable](OneTile/Stable.lean)
  proves that for the indicated layers and their coprime products the
  rotated basic tests follow from the unrotated one.
  [Shear](OneTile/Shear.lean) and [Graph](OneTile/Graph.lean)
  prove exact coverage of the basic windows for a graph with both
  position squares, and reduce the other tests to bijectivity.
* [Channel](OneTile/Channel.lean) derives the invariance and exclusion
  equations for a monitored direct factor of the quotient. Exclusion uses
  independence of the monitored outputs under the designated input shifts.
  `batch_equation` allows repeated output offsets in clock tests.
  [Address](OneTile/Address.lean) checks the four-edge paths, uniqueness
  of the assigned lines and transmission of a bit around a cycle.
* [Forbidden](OneTile/Forbidden.lean) realizes forbidden tuples as
  exact-cover equations when the context and private digits are additive
  projections with a common right inverse and each colour reads only its
  own digits and the context. Excluding all nonconstant tuples forces
  live copies to agree on a single label. [Separation](OneTile/Separation.lean)
  chooses private inputs that distinguish all differing symbol vectors
  at once. The same bar tiling respects the decoded symbols and the other
  seed outputs, with any given period unchanged.
* [Frame](OneTile/Frame.lean) checks the exclusion cycle, the existence
  of an active axis for a nonconstant frame, and the inactive perpendicular
  direction for the sum frame. [Symbol](OneTile/Symbol.lean) proves
  symbol uniqueness, simultaneous separation, address bijectivity and the
  implication-cycle argument.
* [Activity](OneTile/Activity.lean) proves the histogram obstruction
  by parity descent. Modulo two the convolution at x is the total minus
  the entry at x. Constant convolution therefore makes all differences
  even. Subtract a constant and halve, then repeat. Applying this twice
  to the two factors gives the required vanishing of mixed differences.
* [Clock](OneTile/Clock.lean) constructs the clock using one
  nonsquare multiplier per field. It proves existence for odd finite
  fields of size greater than five, verifies both relative signs and
  the multiplicities, and forces activity from uniform counts.
  [Slots](OneTile/Slots.lean) proves the block-size arithmetic
  and bijectivity of the shared permutation.
* [Ordinary](OneTile/Ordinary.lean) proves activity from the batch
  equation for ordinary and auxiliary lines under the specified colour
  dependence. It inverts the chosen ordinary digit while retaining the
  others. [OrdinaryTurns](OneTile/OrdinaryTurns.lean) and
  [Ignore](OneTile/Ignore.lean) handle rotations of the clock and
  invariance tests. [OrdinaryTests](OneTile/OrdinaryTests.lean)
  packages the local tests as nonempty finite sets. `Ordinary.realize`
  uses one graph for all four rotations. `Ordinary.decode` recovers
  clock independence and at least one active label from those tests.
* [Blocks](OneTile/Blocks.lean), [Position](OneTile/Position.lean)
  and [Window](OneTile/Window.lean) verify block inversion, both even
  and odd position batches, sliding-window phase independence and the
  reverse activity test under the stated local record hypotheses.
* [Seed](OneTile/Seed.lean) proves the common permutation and
  inversion rules for two seeds. [RotatedClock](OneTile/RotatedClock.lean)
  identifies the physical rotations in eigenbasis coordinates.
  [PositionSeed](OneTile/PositionSeed.lean) and
  [PositionEquation](OneTile/PositionEquation.lean) check the basic
  test and the four turns of a position test on one fixed graph with
  the clock, both private digits and the free high offset.
* [SharedPosition](OneTile/SharedPosition.lean) and
  [SharedTurns](OneTile/SharedTurns.lean) put two such seeds on
  a single position square. The untested channel's inputs are recoverable
  from the target. Its free offsets absorb the remaining outputs.
  [Patterns](OneTile/Patterns.lean) realizes the three cases in the
  draft. Both seeds can be active everywhere, their active sets can be
  nonempty and disjoint, or one can be active only at a prescribed point
  with the other active everywhere. [PositionPair](OneTile/PositionPair.lean)
  supplies all choices from any seven increasing indices of the prime
  sequence. These local existence proofs feed into the finite
  certificate search in [Mask.reduction](OneTile/MaskReduction.lean).
* [Runs](OneTile/Runs.lean) proves that a nonconstant column with a
  period prime to three forces a horizontal bar through it, and gives
  the selected-triple consequence. [Order](OneTile/Order.lean)
  recovers both affine coordinates with a common sign from the two
  families of run tests.
* [Source](OneTile/Source.lean) connects centred bars to
  LeanTrominoes.PeriodicTrominoPrefill.planeProblem .I. Theorem
  common_vertex gives the final colouring equivalence for a legal
  prefill when the free cells form a single distinguished class and
  each prescribed footprint is monochromatic.
* [Legality](OneTile/Legality.lean) proves a primitive-recursive
  test for full rank and compatibility. Two prescribed tiles can overlap
  only at a relative shift equal to the difference of two motif cells.
  Check whether that shift belongs to the period lattice and, if so,
  whether the shifted footprints agree wherever they meet. This accepts
  duplicate descriptions.
* [Rectangles](OneTile/Rectangles.lean) chooses six times the absolute
  determinant as a square period. It enumerates translated motif bars
  using both lattice coefficients modulo that period. Each orbit is the
  product of its projections because one coordinate is constant. The
  all-zero class consists exactly of the free cells, and legality forces
  every bit to be constant along a prescribed bar. Invalid inputs map
  to a period-zero instance. The encoding and the bit predicate are
  primitive recursive.

## Compiling ordinary variables

The input to [Copies.Labeled](OneTile/BundlePlanes.lean) is a
background group W × D. The basic offsets are (w(b),d) for every
window index b and every output d in D. At a target x in W a solution
selects one index b and one output. The corresponding source point
in W is x − w(b). The labelled problem requires all of the following.

* The background passes its basic test and all rotations of the given
  additional tests.
* At each source point the ordinary variables take a tuple of values
  satisfying a prescribed relation. The variables can have different
  finite alphabets.
* A seed rule designates a variable, one of its values, a projection
  of the background output and a family of input shifts. The variable
  ignores these shifts. Whenever it has the designated value, the
  projected seed output is constant across the shifted targets.
  Both the projection and the shifts have to respect rotation.
* On each bar plane there is a tiling respecting the window index, the
  background output and the entire tuple of symbols read at the selected
  source point.

[Copies.compile](OneTile/Compiled.lean) eliminates the ordinary
variables and rules. Its output uses a single set in an enlarged group
and a finite family of nonempty offset sets when the background and
rule indices are finite and the original tests are nonempty. The proof
allows an extra condition on each bar tiling, such as a prescribed
period. The following steps are checked in Lean.

1. [Monitor](OneTile/Monitor.lean) lifts a test to an arbitrary
   surjective projection of the output group. Free offsets account for
   all the other outputs. The lifted equation is equivalent to the local
   equation on every input slice. [MonitorTurns](OneTile/MonitorTurns.lean)
   handles the common translation of the windows under rotation.
   [ShiftFamily](OneTile/ShiftFamily.lean) and
   [JointExclusion](OneTile/JointExclusion.lean) check invariances
   and forbidden tuples through all four rotations.
2. [OrdinaryData](OneTile/OrdinaryData.lean) assigns prime clock
   and private digits. [Bundle](OneTile/Bundle.lean) embeds the
   individual coordinates in one product. [BundleTests](OneTile/BundleTests.lean)
   shows that every choice of active labels in a passing cover satisfies
   the pointwise relation. [BundleFamily](OneTile/BundleFamily.lean)
   lists the tests independently of the solution.
3. [Extension](OneTile/Extension.lean) preserves every old test
   when new channels are added. In reverse it recovers a solution on
   any fixed slice of the new inputs. [BundleAttach](OneTile/BundleAttach.lean)
   attaches the ordinary output functions at the selected source.
4. [BundleCopies](OneTile/BundleCopies.lean) uses one copy of each
   variable for each ordered pair of background points, including pairs
   of equal points. This larger choice of copy set allows a single tuple
   of private digits to separate all symbols across the entire quotient.
   [BundleSlice](OneTile/BundleSlice.lean) proves that targets
   selecting the same record read the same symbols. The decoder uses
   one fixed slice for every bar plane and every seed rule.
5. [Gate](OneTile/Gate.lean) proves the two-channel exclusion by
   constructing a collision when both channels are active.
   [SeedRule](OneTile/SeedRule.lean) enforces the independence of
   the two observations, and [RuleTransfer](OneTile/RuleTransfer.lean)
   transfers each conditional restriction in both directions.
6. [ManySquares](OneTile/ManySquares.lean) and
   [BundleLayer](OneTile/BundleLayer.lean) construct the lattice
   quotient for any finite number of channels. They choose pairwise
   coprime prime moduli avoiding the background modulus and verify
   the action of a physical quarter-turn on each pair of coordinates.
   [ScaleLayer](OneTile/ScaleLayer.lean) rescales the old quotient
   by the inverse of the spacing multiplier. [Enlarged](OneTile/Enlarged.lean)
   proves that the original bar-plane positions are unchanged.

For the one-tile conclusion the background must be a stable layer
whose rotation acts separately on W and D. The target positions along
the scaled lattice steps must have zero D coordinate. These are explicit
hypotheses of [Copies.combine](OneTile/CompiledTile.lean). The
construction uses classical finite enumerations to assign primes and
arrange the exclusion cycle.

## Guarded rules and the circuit quotient

The frame chooses which of two perpendicular directions is used for
the directional tests. The choice has to work simultaneously for the
entire quotient and every bar plane.

* [Constraint](OneTile/Constraint.lean) packages a finite test
  family with proofs for both directions of the compiler. A request
  observes ordinary symbols at the selected source and outputs at the
  target. `Constraint.all` combines finitely many requests.
  [Directional](OneTile/Directional.lean) gives the one-tile
  theorem `Copies.directional` and the program interface
  `Copies.program_with`. The latter requires a proof that the supplied
  program actually describes the assembled tests.
* [Guard](OneTile/Guard.lean) rotates the frame shift and the
  other shift together. [GuardInputs](OneTile/GuardInputs.lean)
  supplies independence conditions. [GuardSquare](OneTile/GuardSquare.lean)
  shows that the diagonal and its quarter-turn span the entire square,
  even over the prime-square ring. [Orient](OneTile/Orient.lean)
  rotates a cover and its bars, including the translation of the
  windows. [Marked](OneTile/Marked.lean) tracks the ordinary
  symbols through this operation. [Chosen](OneTile/Chosen.lean)
  then puts a nonconstant frame into the chosen orientation.
* [GuardLabels](OneTile/GuardLabels.lean),
  [GuardPair](OneTile/GuardPair.lean) and
  [GuardCompile](OneTile/GuardCompile.lean) implement a guarded
  invariance for ordinary symbols. [ThreeCycle](OneTile/ThreeCycle.lean)
  supplies a three-channel exclusion for conditional seed rules.
  [GuardDigit](OneTile/GuardDigit.lean) uses one private digit to
  test a specified symbol. [GuardSeed](OneTile/GuardSeed.lean)
  verifies encoding and decoding. [GuardFamily](OneTile/GuardFamily.lean)
  packages the five independence tests and the cycle as
  `Guard.seedConstraint`. When the frame changes in the chosen direction
  and the specified symbol occurs, the seed must ignore its designated
  shift. The perpendicular constraint becomes vacuous for the sum frame.
* [GuardSupport](OneTile/GuardSupport.lean) enforces dependence
  on given coordinates by testing shifts in the kernel of a projection.
  Independent supports allow one frame witness to enforce a rule at
  every target. [Dummy](OneTile/Dummy.lean) and
  [GuardedPhase](OneTile/GuardedPhase.lean) remove the entire
  dummy coordinate, including the low digit, from a symbol or seed
  already invariant under shifts of its high digit.
* [Control](OneTile/Control.lean) derives nonconstancy from two
  activity witnesses with disjoint permissions and obtains activity
  from a suitable bijection. [GuardAddress](OneTile/GuardAddress.lean)
  derives affine coordinate functions with a shared nonzero slope from
  separate dependence, a guarded sum equation and a nonconstant second
  coordinate.

[ProductLayer](OneTile/ProductLayer.lean) rescales each factor by
the inverse of the other's bar spacing before taking the CRT product.
[CoreLayer](OneTile/CoreLayer.lean) combines the period square
with the two position squares. At a lattice step (i,j), the period
reads (i,j) modulo N and the high position digits read (i,j) modulo p
and (j,−i) modulo q. [Background](OneTile/Background.lean) adds
independent clock and output squares with opposite rotation factors.

[CircuitSlots](OneTile/CircuitSlots.lean) verifies that the position
blocks, frame and address roles use distinct primes. Positions use
indices 2 and 9. Their paired private digits use 5, 6, 12 and 13.
The frame has tag (11,0,false), separate from the address tags.
[CircuitLayer](OneTile/CircuitLayer.lean) constructs the resulting
quotient and proves the formulas for its offsets, rotation and bar
planes. [CircuitFrame](OneTile/CircuitFrame.lean) checks the
embedded frame directions and both dummy windows. [CircuitRead](OneTile/CircuitRead.lean)
proves that low address digits survive every window shift, that two
distinct squares can be set independently and that their coordinate
kernels are stable under rotation. It checks the canonical sum frame
and specializes the affine decoding theorem to each address square.

## From a tiling to the circuit wires

* [WindowTest](OneTile/WindowTest.lean) drops specified digits
  from the basic window. The exact cover test is equivalent to a
  bijection recording both the monitored output and the omitted
  digits. The window need only split at zero in those digits, which
  permits carries in the low-digit lift. [AuxActivity](OneTile/AuxActivity.lean)
  combines this bijection with the clock tests to force activity
  somewhere on each line.
* [CircuitWindow](OneTile/CircuitWindow.lean) and
  [CircuitSeed](OneTile/CircuitSeed.lean) place these tests on
  the circuit quotient. [CircuitControl](OneTile/CircuitControl.lean)
  gives the two controls disjoint sets of allowed values.
  [AddressBook](OneTile/AddressBook.lean) proves `Copies.Forced`
  for the frame. [AddressCompiler](OneTile/AddressCompiler.lean)
  derives an affine pair with a shared nonzero slope on each address
  square. [AddressPlanes](OneTile/AddressPlanes.lean) uses these
  maps to find a whole bar plane at any requested address.
* [ComparisonTests](OneTile/ComparisonTests.lean) forces activity
  on each comparison line. [CircuitWires](OneTile/CircuitWires.lean)
  uses the two directed paths of a wire to prove equality of its endpoint
  bits. [WireCompiler](OneTile/WireCompiler.lean) retains the
  labels and output of the same cover along with the respecting
  vertex planes. [WireBits](OneTile/WireBits.lean) characterizes
  circuit solvability by Boolean wires with these planes, the rectangle
  products and the coordinate conditions.
* [CoordinateLocks](OneTile/CoordinateLocks.lean) guards shifts
  preserving a single coordinate. [VertexTests](OneTile/VertexTests.lean)
  and [VertexDecode](OneTile/VertexDecode.lean) recover the four
  one-variable functions and the rectangle conjunctions. The selector
  bits on each axis are periodic in the corresponding position prime.
  [VertexCompiler](OneTile/VertexCompiler.lean) compiles this
  subsystem and allows further position tests.
* [PositionActivity](OneTile/PositionActivity.lean) omits the
  low dummy digit and one high private digit. [CircuitPosition](OneTile/CircuitPosition.lean)
  and [PositionPorts](OneTile/PositionPorts.lean) implement all
  four channels. [FrameTransfer](OneTile/FrameTransfer.lean) moves
  the active frame line to each target while keeping the monitored
  output and tag fixed. [PositionGuard](OneTile/PositionGuard.lean)
  uses this to remove the high dummy phase and obtain activity for
  every fixed companion digit on the same cover as the decoded wires.
* [SelectorGuard](OneTile/SelectorGuard.lean) requires the first
  seed to be constant at a selector vertex when its bit is false.
  The Chinese remainder theorem realizes the active position on the
  selected bar plane while preserving all other core coordinates.
  Hence each selector bit occurs. [SelectorCompiler](OneTile/SelectorCompiler.lean)
  turns occurrence and periodicity into a witness supported on one
  residue. Vertical bars respect this witness in the coordinates
  used by `Circuit.Check`.
* [RunGuard](OneTile/RunGuard.lean) adds two permission bits per
  axis. A false bit forces the corresponding seed to be constant in
  its first private coordinate. Hence each bit is true somewhere
  along every perpendicular test line. At each selected run vertex,
  at most one bit may be true. The horizontal wire's permission pair
  depends only on x, ξ, η and the address. The vertical pair depends
  only on y, ξ, η and the address.
* [RunPlane](OneTile/RunPlane.lean) reads these bits on the wire's
  own bar plane. A Boolean input passed through when permitted and
  set to false otherwise gives a probe with precisely the required
  activity. [RunDecode](OneTile/RunDecode.lean) obtains both
  families of probes in both orientations. [RunCompiler](OneTile/RunCompiler.lean)
  proves the full reverse implication.

## From a circuit solution to the simultaneous cover

* [ForwardBase](OneTile/ForwardBase.lean) constructs an exact cover
  for arbitrary output tables by recovering the position indices first
  and subtracting the stored digits second.
  [ForwardSystem](OneTile/ForwardSystem.lean) lists the conditions
  sufficient for this cover to realize the full system.
* [ForwardMessage](OneTile/ForwardMessage.lean) routes the canonical
  bits to the incident vertices. [ForwardBody](OneTile/ForwardBody.lean)
  chooses the position recipes and permission bits.
  [ForwardLocks](OneTile/ForwardLocks.lean) checks their dependencies.
  [ForwardPlanes](OneTile/ForwardPlanes.lean) gives each vertex a
  bar tiling that preserves the required signals, coordinates and modes.
  [ForwardRespect](OneTile/ForwardRespect.lean) transfers these
  tilings to the full records under a locality condition.
* [ForwardPosition](OneTile/ForwardPosition.lean) defines the common
  displacement and the two private outputs.
  [ForwardGuards](OneTile/ForwardGuards.lean) verifies the guard
  implications. [ForwardAux](OneTile/ForwardAux.lean) constructs
  the control and comparison tables. [ForwardPorts](OneTile/ForwardPorts.lean)
  places their outputs on distinct ports and checks the shared digits.
  [ForwardLocal](OneTile/ForwardLocal.lean) proves locality.
  [ForwardLimits](OneTile/ForwardLimits.lean) and
  [ForwardTests](OneTile/ForwardTests.lean) check the permissions
  and clock locks.
* [TurnBatch](OneTile/TurnBatch.lean) reduces the rotated window
  tests to uniqueness at a common target, using equal finite cardinalities.
  [ForwardTurn](OneTile/ForwardTurn.lean) projects the rotations.
  [ForwardGeometry](OneTile/ForwardGeometry.lean) recovers the
  transverse coordinates. [ForwardClock](OneTile/ForwardClock.lean)
  relates the physical inputs and outputs to the rotated clock.
  [ForwardAuxTest](OneTile/ForwardAuxTest.lean) and
  [ForwardChecks](OneTile/ForwardChecks.lean) apply the table
  inverses to both families of auxiliary tests.
* [ForwardPlot](OneTile/ForwardPlot.lean) identifies each position
  graph. [ForwardShift](OneTile/ForwardShift.lean) recovers its
  offset parameters. [ForwardTransverse](OneTile/ForwardTransverse.lean)
  proves that two candidates use the same recipe.
  [ForwardFinish](OneTile/ForwardFinish.lean) applies the position
  inversion and combines all the tests.

## From the source to the circuit

* [Triples](OneTile/Triples.lean) builds bar partitions from
  disjoint triples. [Probe](OneTile/Probe.lean) realizes the run
  test using both position seeds and decodes it using just one fixed
  choice of their companion digits. [Coordinates](OneTile/Coordinates.lean)
  combines the selectors, intervals and mixed windows. Each axis is
  recovered up to a sign and a translation.
* [Move](OneTile/Move.lean) transports bar tilings through signed
  coordinate changes or transposition. [Grid](OneTile/Grid.lean)
  recovers the rectangle membership vector from the two axes and the
  common vertex. Both steps preserve any square period of the input
  tiling.
* [Lines](OneTile/Lines.lean) assigns activity throughout the product
  of address axes, including unused lines. [Routing](OneTile/Routing.lean)
  routes each Boolean wire along two directed paths of four edges.
  Comparisons force equality of the bits at its ends. The forward proof
  constructs respecting planes at intermediate and unused addresses too.
* [Requests](OneTile/Requests.lean) and [Circuit](OneTile/Circuit.lean)
  specify the actual vertices and wires. Each bar vertex sees the column
  and row bits separately and sends their conjunction to the common
  vertex. Thus it needs a tiling respecting both bits. For the generated
  orbits [BarVertex](OneTile/BarVertex.lean) constructs such a tiling
  by aligning parallel triples with the prescribed bar. This step uses
  divisibility of the period by three. The reduction starts from the
  source problem because arbitrary rectangle lists need not come with
  these separate tilings.
* [Comparison](OneTile/Comparison.lean) proves local inversion of
  the comparison tables and shows that their outputs depend on the
  transmitted bits only at the two endpoints. [ComparisonPlanes](OneTile/ComparisonPlanes.lean)
  supplies one tiling per address respecting those outputs for all
  private inputs and clocks. [AxisIndex](OneTile/AxisIndex.lean)
  reserves the first fourteen primes for the two position pairs and
  gives every address axis ten distinct further indices. Prime lookup
  from the numerical tag is computable.

## The four-key reduction

[FourKey](OneTile/FourKey.lean) moves each cell of a 30 by 30
square by a multiple of 30 in each coordinate. The four recesses in
Section 6 become the four protruding keys. The resulting shape has
900 distinct pixels, is invariant under rotation about (29/2,29/2)
by a quarter-turn, and has exactly one representative in every residue
class modulo 30. Replacing a cell x by a copy at 30x therefore takes a
lattice tiling to a lattice tiling. The converse needs rigidity.

[KeyCounts](OneTile/KeyCounts.lean) checks the cell counts in
Figure 3. The body inside the base square has 832 cells. The bottom
recess has 17 cells, including the entrance gate at (8,0). The chamber
behind that gate has 16 cells.

### A local check with four offsets per orientation

The Lean proof uses a short overlap test in place of classifying
components after removing a gate. Work in the coordinates of a fixed
host tile. Consider a guest pixel meeting the open rectangle
|x − 8| < 1/2, |y − 2| < 1/4. The walls on either side constrain the
entire pixel to a strip of width one. The transverse row (a,b) of its
orthogonal matrix satisfies |a| + |b| ≤ 1 and a² + b² = 1. Hence it
is a signed coordinate vector. [NeckMotion](OneTile/NeckMotion.lean)
proves this for real motions. Quarter-turn symmetry leaves two cases,
translation and translation after a vertical reflection.

Write p for the guest pixel in its own coordinates after this rotation.
Its center in the host coordinates differs from (8,2) by strictly less
than one in each coordinate. If the guest also has a pixel at p plus an
offset listed below, the open squares of that pixel and the corresponding
host pixel overlap.

| Orientation | Guest offsets | Host pixels |
| --- | --- | --- |
| Either | (−1,0), (1,0) | (7,2), (9,2) in either order |
| Translation | (0,6), (1,2) | (8,8), (9,4) |
| Reflection | (3,5), (3,2) | (5,7), (5,4) |

[FourKey.checked](OneTile/Neck.lean) checks all 900 choices of p by
kernel reduction. Every reflected case overlaps. The only possible
unreflected p is (8,32). The two side walls force zero horizontal shift.
The guest pixels (8,37) and (9,35) against host pixels (8,8) and (9,4)
force the vertical shift to be exactly −30, even for real translations.
See [NeckAlignment](OneTile/NeckAlignment.lean) and
[Motion.neighbor](OneTile/NeckHost.lean).

### Recovering the original tiling

[KeyGrid](OneTile/KeyGrid.lean) propagates the lattice neighbor
rule. [KeyReduction](OneTile/KeyReduction.lean) normalizes one
copy by reflecting the whole tiling if necessary, splits all placements
into keys, and reads off the original lattice placements. This gives
`Tiles s ↔ GridTiles (replace s)` with reflections allowed on the right.

For the real plane, `PlaneTiles` requires exactly one covering placement
at Lebesgue-almost every point. Each pixel is the closed unit square
centered at its lattice point. [Rigid](OneTile/Rigid.lean) checks
changes of frame and [PixelFrame](OneTile/PixelFrame.lean) checks
how lattice frames transport closed squares. The theorem `orthogonal`
derives the motion parameters from any two orthonormal matrix columns.

Almost-everywhere uniqueness gives a dense set of uniquely covered
points. [Mosaic](OneTile/Mosaic.lean) uses density to split the
parents into keys. Each key is contained in the closure of its open
pixels, so no key can meet another's interior. In the coordinates of
one key, [RealGrid](OneTile/RealGrid.lean) forces a properly
rotated key at every site of the grid. [RealRecovery](OneTile/RealRecovery.lean)
recovers a lattice tiling from those keys. To prove uniqueness at a
site, it suffices to compare the two candidate parents' keys at that
site. The argument does not require a separate classification of
every other placement.

In the forward direction, `thicken` discards the measure-zero set of
pixel boundaries by rounding both real coordinates almost everywhere.
This proves equivalence for existence. Transfer of two independent
periods from real motions and the general co-RE upper bound for
Euclidean tiling remain outside this formalization.

## Periodicity

[Retention](OneTile/Retention.lean) proves that any respecting
tiling for the generated rectangles already contains the prescribed
bars. A bar meeting a prescribed one has all its cells in that orbit.
Their combined span is at most four, while the period is at least six,
so all three cells belong to the same copy. This yields a periodic
completion directly when the respecting tiling has a square period.

There is also a shorter route to the existential corollary.
[PeriodTable](OneTile/PeriodTable.lean) checks a finite table of
placements in one period square. Uniqueness compares the full displacements
of candidate tiles so that overlapping periodic copies are detected even
when their origins agree modulo the period. [PeriodicSearch](OneTile/PeriodicSearch.lean)
proves that this check is primitive recursive and that having a tiling
with two independent periods is recursively enumerable. If every tileable
output of a computable reduction had such a tiling, positive and negative
instances would both be recursively enumerable. Post's theorem would
then give a decision procedure. Applying this argument to the numerical
compiler preserves central symmetry. The conclusion excludes two
independent periods. It makes no claim about a single period.

## Searching for a circuit compilation

[MaskReduction](OneTile/MaskReduction.lean) proves
`Circuit.Problem ≤₀ Numerical.Problem`. It searches for a finite
certificate of a correct compilation. This avoids computing the choices
of primes, labels and representatives made by the existence proof.

* [MaskProof](OneTile/MaskProof.lean) specifies a numerical test
  family, plane representatives, forward masks, reverse coordinate
  changes and finite patches. The first test separates the planes.
  A forward witness is a passing background together with a mask for
  each plane. Mask agreement implies agreement of the plane records,
  which allows the circuit's bar tilings to be used on those planes.
* For every passing background, the checker requires a finite obstruction
  to a bar partition or a way to read all common and row labels from
  plane records. [MaskPatch](OneTile/MaskPatch.lean) proves by
  compactness that every background with no partition has such a finite
  obstruction. Patch tests allow bar centers outside the patch.
* [MaskModel](OneTile/MaskModel.lean) tracks these labels through
  the construction. [MaskTotal](OneTile/MaskTotal.lean) produces
  a certificate for every nonzero period. [MaskBounds](OneTile/MaskBounds.lean)
  reduces the agreement conditions to finite grids, and
  [MaskEffective](OneTile/MaskEffective.lean) proves that the
  checker is primitive recursive. Thus unbounded search terminates for
  admissible periods. Other periods map to `Numerical.impossible`.
  The proof gives no practical bound on the search time or tile size.

## Source hardness

[Orientation](OneTile/Orientation.lean) connects the upstream
drawing compiler to `Mask.symmetric_reduction`. It supplies a computable
map from periodic orthogonal drawings to nonempty centrally symmetric
tiles. For every well-formed drawing, orientability is equivalent to
tilability of the output. This intermediate theorem can be checked with
`lake build OneTile.Orientation` before building the Wang reduction.

The source theorem is
`LeanTrominoes.CompletionPattern.IBricks.iCompletion_coREHard` in
[the pinned upstream revision](https://github.com/edemaine/lean-trominoes/blob/6d5b36c15cec6cb18d30137b7f1c7fb92ea24332/LeanTrominoes/Tiling/Completion/CompletionIHardness.lean).
The default build leaves this source theorem as an explicit premise.
[Hardness](OneTile/Hardness.lean) imports it directly to supply
`source_hard`. Its main lattice statements are `tiles_coREComplete`,
`tiles_undecidable`, `central_undecidable` and
`central_no_double_period`. The real-plane statements are
`FourKey.rotations_undecidable`, `FourKey.isometries_undecidable` and
`FourKey.symmetric_undecidable`.
