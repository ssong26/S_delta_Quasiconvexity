import Mathlib
import Main

/-!
Independent formalization of `PROBLEM.md`, written BEFORE opening anything in `lean/`.
-/

namespace MyStatement

open MeasureTheory

/-- Standard 2D Euclidean plane ℝ². -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- 2×2 real matrix. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- P(F) = ½ √((F₁₁ + F₂₂)² + (F₂₁ − F₁₂)²). -/
noncomputable def P (F : Mat2) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt ((F 0 0 + F 1 1) ^ 2 + (F 1 0 - F 0 1) ^ 2)

/-- ρ(F) = ½ √((F₁₁ − F₂₂)² + (F₂₁ + F₁₂)²). -/
noncomputable def rho (F : Mat2) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt ((F 0 0 - F 1 1) ^ 2 + (F 1 0 + F 0 1) ^ 2)

/-- x = P + ρ (equals the Euclidean operator norm of F). -/
noncomputable def xVal (F : Mat2) : ℝ := P F + rho F

/-- y = P − ρ (satisfies x * y = det F). -/
noncomputable def yVal (F : Mat2) : ℝ := P F - rho F

/-- S_δ(F) as defined piecewise in PROBLEM.md. -/
noncomputable def SDelta (δ : ℝ) (F : Mat2) : ℝ :=
  let x := xVal F
  let y := yVal F
  let p := x - 1
  let q := 1 - y
  let ell := δ * (x - y - δ)
  if p ≤ 0 then max 0 ell
  else if p ≤ δ ∧ q ≤ δ then p * q
  else ell

/-- Action of a 2×2 matrix on ℝ² as a vector. -/
noncomputable def applyMat (F : Mat2) (v : R2) : R2 :=
  WithLp.toLp 2 (F.mulVec v.ofLp)

/-- Embedding of an integer lattice vector ℤ² into ℝ². -/
noncomputable def intVec (n : Fin 2 → ℤ) : R2 :=
  WithLp.toLp 2 (fun i => (n i : ℝ))

/-- The closed unit square Q = [0, 1]². -/
def unitSquare : Set R2 :=
  {x | ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1}

/-- The Jacobian matrix (∇u)ᵢⱼ = ∂uᵢ/∂xⱼ via Fréchet derivative. -/
noncomputable def gradMat (u : R2 → R2) (z : R2) : Mat2 :=
  fun i j => (fderiv ℝ u z (EuclideanSpace.single j (1 : ℝ))) i

/-! Bridge lemmas (added by the checker). Everything else is the independent file, unchanged. -/
theorem SDelta_eq (δ : ℝ) : SDelta δ = Morrey.S δ := by
  funext F
  have hP : P F = Morrey.P F := by unfold P Morrey.P; ring
  have hR : rho F = Morrey.R F := by unfold rho Morrey.R; ring
  have hx : xVal F = Morrey.X F := by unfold xVal Morrey.X; rw [hP,hR]
  have hy : yVal F = Morrey.Y F := by unfold yVal Morrey.Y; rw [hP,hR]
  simp only [SDelta, Morrey.S, Morrey.s, Morrey.ell, hx, hy, sub_nonpos]

theorem applyMat_eq (F : Mat2) (v : R2) : applyMat F v = Morrey.action F v := by
  ext i
  fin_cases i <;> simp [applyMat, Morrey.action, Morrey.pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem intVec_eq (n : Fin 2 → ℤ) : intVec n = Morrey.shift n := rfl

theorem unitSquare_eq : unitSquare = Morrey.cell := rfl

theorem basis0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = Morrey.e0 := by
  ext i; fin_cases i <;> simp [Morrey.e0, Morrey.pair]

theorem basis1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = Morrey.e1 := by
  ext i; fin_cases i <;> simp [Morrey.e1, Morrey.pair]

theorem gradMat_eq (u : R2 → R2) (z : R2) : gradMat u z = Morrey.jacobian u z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gradMat, Morrey.jacobian, basis0, basis1]

/-- Statement of the theorem in PROBLEM.md. -/
theorem main_theorem
    (δ : ℝ) (hδ : 0 < δ)
    (F₀ : Mat2)
    (u : R2 → R2)
    (hu_lip : ∃ L : NNReal, LipschitzWith L u)
    (hu_per : ∀ (z : R2) (n : Fin 2 → ℤ),
      u (z + intVec n) - applyMat F₀ (z + intVec n) = u z - applyMat F₀ z) :
    IntegrableOn (fun z => SDelta δ (gradMat u z)) unitSquare volume ∧
    SDelta δ F₀ ≤ ∫ z in unitSquare, SDelta δ (gradMat u z) := by
  obtain ⟨L, hL⟩ := hu_lip
  have h := Morrey.main_theorem δ hδ F₀ u L hL (fun z n => by
    have := hu_per z n
    rwa [applyMat_eq, applyMat_eq, intVec_eq] at this)
  simp only [SDelta_eq, gradMat_eq, unitSquare_eq]
  exact h

#print axioms main_theorem

/-- Converse: the independent statement gives back exactly `Morrey.main_theorem`. -/
theorem converse (H : ∀ (δ : ℝ), 0 < δ → ∀ (F₀ : Mat2) (u : R2 → R2), (∃ L : NNReal, LipschitzWith L u) →
      (∀ (z : R2) (n : Fin 2 → ℤ), u (z + intVec n) - applyMat F₀ (z + intVec n) = u z - applyMat F₀ z) →
      IntegrableOn (fun z => SDelta δ (gradMat u z)) unitSquare volume ∧
      SDelta δ F₀ ≤ ∫ z in unitSquare, SDelta δ (gradMat u z))
    (δ : ℝ) (hδ : 0 < δ) (F₀ : Morrey.Mat) (u : Morrey.Plane → Morrey.Plane) (L : NNReal) (hu : LipschitzWith L u)
    (hper : ∀ (x : Morrey.Plane) (n : Fin 2 → ℤ),
      u (x+Morrey.shift n)-Morrey.action F₀ (x+Morrey.shift n) = u x-Morrey.action F₀ x) :
    IntegrableOn (fun x => Morrey.S δ (Morrey.jacobian u x)) Morrey.cell ∧
      Morrey.S δ F₀ ≤ ∫ x in Morrey.cell, Morrey.S δ (Morrey.jacobian u x) := by
  have h := H δ hδ F₀ u ⟨L, hu⟩ (fun z n => by rw [applyMat_eq, applyMat_eq, intVec_eq]; exact hper z n)
  simpa only [SDelta_eq, gradMat_eq, unitSquare_eq] using h
#print axioms converse

end MyStatement
