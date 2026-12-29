# Lean 4 proof of the main theorem

Lean 4.36.0, Mathlib v4.36.0. The theorem is `Morrey.main_theorem` in [`src/Main.lean`](src/Main.lean):

```lean
theorem main_theorem (δ : ℝ) (hδ : 0 < δ) (F₀ : Mat) (u : Plane → Plane) (L : NNReal) (hu : LipschitzWith L u)
    (hper : ∀ (x : Plane) (n : Fin 2 → ℤ), u (x+shift n)-action F₀ (x+shift n) = u x-action F₀ x) :
    IntegrableOn (fun x => S δ (jacobian u x)) cell ∧ S δ F₀ ≤ ∫ x in cell, S δ (jacobian u x)
```

This is Theorem 1.1 of the paper. There are no further hypotheses, no `sorry`, and the only axioms are `propext`,
`Classical.choice` and `Quot.sound`. The theorem on the truncated determinant (Appendix A) and Kirszbraun's theorem in the plane
are proved here as well.

## Definitions in the statement

| Lean | Meaning | Paper | File |
|---|---|---|---|
| `P A`, `R A` | √((a₁₁+a₂₂)²+(a₂₁−a₁₂)²)/2, √((a₁₁−a₂₂)²+(a₂₁+a₁₂)²)/2 | P, ρ | A.lean |
| `X A`, `Y A` | P+ρ, P−ρ | x, y | A.lean |
| `ell d x y` | δ(x−y−δ) | ℓ_δ | A.lean |
| `s d x y`, `S d A` | the piecewise definition | S_δ | A.lean |
| `Plane` | ℝ² with the Euclidean norm | ℝ² | B.lean |
| `cell` | [0,1]² | Q | B.lean |
| `shift n` | translation by an integer vector | | B.lean |
| `action A` | x ↦ Ax | F₀x | DNorm.lean |
| `jacobian u x` | matrix of the derivative; 0 where u is not differentiable (a null set) | ∇u | Final.lean |

`Main.lean` also proves `X_eq_norm` (X is the operator norm), `X_mul_Y` (XY = det) and `cell_area` (the cell has area 1).

[`src/Bridge.lean`](src/Bridge.lean) contains a formal statement of the theorem that was written by an AI system from the
statement in ordinary language, before it saw this code. The file proves that this statement and `Morrey.main_theorem` are equivalent.

## Where to find the parts of the paper

| Paper | Theorem | File |
|---|---|---|
| Appendix A | `L_quasiconvex` | Final.lean |
| Section 2 | `G_quasiconvex`, `S_reduction` | C.lean |
| Section 3 | `periodicExtension` | D3.lean |
| Section 4 | `D_reduction` | D.lean |
| Sections 5 to 7 | `E7_reduction`, `countReduction` | E7.lean, GCount.lean |
| Section 8 | `normalEight` | NormalEight.lean |
| Section 9 | `denseClass` | GFinal.lean |
| Section 11 | `density10` | HFinal.lean |
| Section 12 | `farA`, `farD` | IFar.lean, JGrid.lean |
| Section 13 | `goodT`, `nearAll` | MGoodT.lean, MNear.lean |
| Theorem 10.1 | `thm5_full` | MThmFive.lean |
| Section 14 | `S_quasiconvex` | GFinal.lean |

The formal proof follows the route of the paper but is not a sentence-by-sentence translation. It guarantees Theorem 1.1, not
every sentence of the paper. Proposition 1.2 (not polyconvex) is not formalised in the form given in the paper.

## Build

    lake exe cache get
    lake build

The build takes about 20 minutes on four cores after the Mathlib cache has been downloaded.
