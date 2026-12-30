---
title: Tiling the Plane by a Single Disconnected Polyomino is Undecidable
author: >-
  [Erik D. Demaine](https://erikdemaine.org/) ·
  [Stefan Langerman](https://algo.ulb.be/sl/)
lang: en
---

We prove co-RE-completeness, and thus undecidability, of the following
problem: given a single finite (possibly disconnected) polyomino, decide
whether it tiles the Euclidean plane ℝ² by translations and rotations, with
or without reflections. More generally, co-RE-hardness holds for any set of
Euclidean motions of ℝ² containing all translations and quarter-turns, as
well as for tiling the integer grid ℤ² by lattice translations and
quarter-turns (optionally with lattice reflections). The prototile can be
taken to be centrally symmetric. The same construction yields a single
centrally symmetric disconnected polyomino that tiles ℝ² by translations and
quarter-turns, yet admits no periodic tiling even under arbitrary Euclidean
motions (including reflections). Our results contrast sharply with
translational monotiling in ℤ² or ℝ², which is decidable and always admits a
periodic tiling whenever a tiling exists. The basis for our construction is a
recent proof by Yang and Shen that translational tiling of ℤ² by two
disconnected polyominoes is undecidable; in fact, our results imply theirs by
taking our centrally symmetric prototile and its 90° rotation, yielding the
first Lean formalization of two-tile translational undecidability and
aperiodicity (even for congruent, centrally symmetric prototiles).

## Read the paper

This project is presented as a **hybrid human/AI paper**:

- **[Paper (PDF)](paper.pdf)** — The **human half**: a human-readable overview
  of the results, historical context, proof ideas, and Lean formalization.
  Also [arXiv:2612.35666](https://arxiv.org/abs/2612.35666).
- **[Technical overview (PDF)](slop.pdf)** — The **AI half**: LLM-written
  definitions, constructions, and proofs, intended for AI consumption rather
  than human reading.

## Source and formalization

The [GitHub repository](https://github.com/slef/one-tile-paper) contains the
document sources, finite algebraic verification code, and a complete Lean 4
formalization of the reduction and main results. Start with
[OneTile/Abstract.lean](https://github.com/slef/one-tile-paper/blob/main/OneTile/Abstract.lean)
for the self-contained definitions and main theorem statements typeset in the
paper, and see
[FORMALIZATION.md](https://github.com/slef/one-tile-paper/blob/main/FORMALIZATION.md)
for checked proofs, axiom audits, and build instructions.
