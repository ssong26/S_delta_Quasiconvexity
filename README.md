# A family of isotropic quasiconvex functions on 2×2 matrices that are not polyconvex

[![Verify Lean proofs](https://github.com/ssong26/S_delta_Quasiconvexity/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/ssong26/S_delta_Quasiconvexity/actions/workflows/verify.yml?query=branch%3Amain)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25773131-blue)](https://doi.org/10.5281/zenodo.25773131)

Siyuan Song. Paper: [`paper/S_delta_paper.pdf`](paper/S_delta_paper.pdf), source [`paper/S_delta_paper.tex`](paper/S_delta_paper.tex); Zenodo, version v1.0.0, https://doi.org/10.5281/zenodo.25773131.

## Result

Let x ≥ |y| be the signed singular values of a real 2×2 matrix F (x is the operator norm, xy = det F). For δ > 0 let
p = x − 1, q = 1 − y, ℓ = δ(x − y − δ) and

    S_δ(F) = max(0, ℓ)   if p ≤ 0,
             p q         if 0 ≤ p ≤ δ and q ≤ δ,
             ℓ           otherwise.

**Theorem.** For every δ > 0 the function S_δ is quasiconvex on 2×2 matrices. It is not polyconvex.

The result does not decide Morrey's question whether rank-one convexity implies quasiconvexity for 2×2 matrices.

## Contents

| Folder | Content |
|---|---|
| `paper/` | the paper |
| `lean/` | Lean 4 proof of the quasiconvexity theorem; see [`lean/README.md`](lean/README.md) for the exact scope |
| `checks/` | numerical search for counterexamples (floating point, not part of the proof) |

## Reproduce

With [elan](https://github.com/leanprover/elan) installed:

    cd lean
    lake exe cache get
    lake build

The numerical search (Python, `pip install -r requirements.txt`), run in `checks/`:

    python search.py 16 600 60 0 1.0            # grid, iterations, seconds, first seed, factor on the positive part
    python search_continuation.py 24 1 60 1.0   # grid, seed, seconds, factor on the positive part

A factor below 1 gives the control described in the paper. The runs are limited by time, so results differ between computers.

## AI use and review status

The author chose the problem and the direction of the work. The mathematics was found by AI systems, mainly Claude Opus 5.6,
with contributions by Gemini Neon and GPT-6.3 Astra Light. The Lean proof was written by GPT-6.3 Astra Light (through Codex) and
completed by Claude Opus 5.6. The author checked the overall logic of the paper and compared the formal statement and its
definitions with the theorem, but did not check the details of all estimates or the Lean proof code. The paper has a full
statement. It has not been peer reviewed.

## Licence

Code (`lean/`, `checks/`): Apache-2.0, see [`LICENSE`](LICENSE). Paper: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
