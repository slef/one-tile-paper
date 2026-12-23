# Tiling the Plane by a Single Disconnected Polyomino is Undecidable

[Website](https://slef.github.io/one-tile-paper/) ·
[Paper (PDF)](https://slef.github.io/one-tile-paper/paper.pdf) ·
[Technical overview (PDF)](https://slef.github.io/one-tile-paper/slop.pdf)

Given a single nonempty finite (possibly disconnected) polyomino, can copies
of it tile the Euclidean plane by translations and rotations, with or without
reflections? We prove that this problem is co-RE-complete, and hence
undecidable, even when the prototile is centrally symmetric. More generally,
co-RE-hardness holds for any set of Euclidean motions containing all
compositions of lattice translations and quarter-turns, as well as for tiling
the integer lattice $\mathbb{Z}^2$ by lattice rigid motions or lattice
isometries. The same construction yields a single centrally symmetric
disconnected polyomino that tiles $\mathbb{R}^2$ by translations and
quarter-turns, yet admits no fully periodic tiling even under arbitrary
Euclidean motions.

## Overview

This repository hosts a **hybrid human/AI paper** together with a complete
Lean 4 formalization:

- **[Paper (PDF)](https://slef.github.io/one-tile-paper/paper.pdf)**
  ([paper.texlish](paper.texlish)): the **human half** — a human-readable
  overview of the results, historical context, proof ideas, and Lean
  formalization. Start here.
  Also [arXiv:2612.35666](https://arxiv.org/abs/2612.35666).
- **[Technical overview (PDF)](https://slef.github.io/one-tile-paper/slop.pdf)**
  ([slop.texlish](slop.texlish)): the **AI half** — LLM-written definitions,
  theorem statements, constructions, and proofs, intended for AI consumption
  rather than human reading.
- **[Lean formalization](#lean-formalization)**: complete checked proofs of
  the reduction and main results. Start with
  [OneTile/Abstract.lean](OneTile/Abstract.lean) for the self-contained
  definitions and main theorem statements typeset in the paper.

## Files and build

- [paper.texlish](paper.texlish): human-written overview of the results,
  proof ideas, and Lean formalization.
- [slop.texlish](slop.texlish): LLM-written technical overview with full
  definitions, constructions, and proofs.
- [paper.bib](paper.bib): bibliography.
- [OneTile/](OneTile/): Lean 4 formalization (with entry points
  [OneTile.lean](OneTile.lean), [OneTile/Abstract.lean](OneTile/Abstract.lean),
  [Audit.lean](Audit.lean), and [AuditHardness.lean](AuditHardness.lean)).
- [FORMALIZATION.md](FORMALIZATION.md): detailed guide to the formalization,
  checked theorems, and build/audit instructions.
- [check-rotation.cpp](check-rotation.cpp): finite algebraic verification
  program for the sign-symmetric clock bijections and position tests.

Build both PDFs with [Texlish](https://texlish.org/) 0.3.2 or later,
LaTeX (including TikZ, subcaption, and tcolorbox), BibTeX, and Make:

```sh
make
```

Alternatively, compile directly without Make:

```sh
texlish --pdf paper.texlish
texlish --pdf slop.texlish
```

Edit the `.texlish` sources, not the generated `.tex` files. Keep prose edits
to `paper.texlish` human-written; LLM-authored material belongs in
`slop.texlish`. The Lean excerpts in `paper.texlish` are quoted verbatim from
[OneTile/Abstract.lean](OneTile/Abstract.lean) by the
[leanquote](https://github.com/slef/leanquote) package (vendored as
[leanquote.sty](leanquote.sty)). Under its default `verify=auto` mode, a stale
local `.olean` triggers an `UNVERIFIED` mark (run `lake build` to refresh);
without a local Lean build (e.g., in CI), quotes build cleanly without marks.

## Website and GitHub Pages

With Pandoc also installed, run `make website` to build both PDFs and the
landing page from [website/index.md](website/index.md), styled by
[website/style.css](website/style.css). The published files are generated in
`build/site/`. To preview locally, run:

```sh
python3 -m http.server 8000 --directory build/site
```

Then open <http://localhost:8000/>.

[The Pages workflow](.github/workflows/pages.yml) builds the papers and website
on pull requests and publishes to GitHub Pages on pushes to `main` or manual
runs on `main`. In the repository's **Settings → Pages**, set **Source** to
**GitHub Actions**. The PDFs are built in CI and are not committed to the
repository.

## Lean formalization

Start with [OneTile/Abstract.lean](OneTile/Abstract.lean), which states all
main $\mathbb{Z}^2$ and $\mathbb{R}^2$ theorems using minimal self-contained
definitions referencing only itself, Mathlib, and `LeanWang.CoRE`.
[OneTile/AbstractBridge.lean](OneTile/AbstractBridge.lean) connects those
statements to the rest of the formalization in [OneTile/](OneTile/) and the
pinned upstream formalizations of periodic straight-tromino completion
(`lean-trominoes`) and Wang tiling undecidability (`lean-wang`).

To build and verify from the repository root:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0 lake build
lake env lean Audit.lean
lake env lean AuditHardness.lean
```

Both audits reject unfinished proofs and any axiom outside Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and verify that
no public definition or theorem statement in `OneTile.Abstract` transitively
references implementation modules in `OneTile` or `LeanTrominoes`. See
[FORMALIZATION.md](FORMALIZATION.md) for subset checks and Linux cgroup-bounded
3 GiB verification via [scripts/check_bounded.sh](scripts/check_bounded.sh).
