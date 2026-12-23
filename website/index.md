---
title: Tiling the Plane by a Single Disconnected Polyomino is Undecidable
author: >-
  [Erik D. Demaine](https://erikdemaine.org/) ·
  [Stefan Langerman](https://algo.ulb.be/sl/)
lang: en
---

Given a single nonempty finite (possibly disconnected) polyomino, can copies
of it tile the Euclidean plane ℝ² by translations and rotations,
with or without reflections? We prove that this problem is co-RE-complete,
and hence undecidable, even when the polyomino is centrally symmetric.
More generally, co-RE-hardness holds for any set of Euclidean motions
containing all compositions of lattice translations and quarter-turns,
as well as for tiling the integer lattice ℤ² by lattice rigid
motions or lattice isometries. The same construction yields a single centrally
symmetric disconnected polyomino that tiles ℝ² by translations and
quarter-turns, yet admits no fully periodic tiling even under arbitrary
Euclidean motions.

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
