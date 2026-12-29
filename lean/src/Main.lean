import GFinal
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

/-- sanity check: `X` is the operator norm (largest singular value) -/
theorem X_eq_norm (A : Mat) : X A = ‖action A‖ := by
  have p : 0 ≤ X A := by unfold X P R;positivity
  apply le_antisymm
  · exact (spectral A _ (norm_nonneg _)).mp fun z => (action A).le_opNorm z
  · exact (action A).opNorm_le_bound p ((spectral A _ p).mpr le_rfl)
/-- sanity check: `X * Y` is the determinant -/
theorem X_mul_Y (A : Mat) : X A*Y A = A.det := by
  have a := Real.sq_sqrt (show 0 ≤ (A 0 0 + A 1 1)^2 + (A 1 0 - A 0 1)^2 by positivity)
  have b := Real.sq_sqrt (show 0 ≤ (A 0 0 - A 1 1)^2 + (A 1 0 + A 0 1)^2 by positivity)
  rw [Matrix.det_fin_two];unfold X Y P R
  linear_combination a/4-b/4
/-- sanity check: the period cell has area one -/
theorem cell_area : (volume : Measure Plane) cell = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv
    (Set.pi univ fun _ => Icc (0:ℝ) 1)
  have e : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.pi univ fun _ => Icc (0:ℝ) 1) = cell := by
    ext x;simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies];rfl
  rw [e,volume_pi_pi] at h
  simpa using h

/-- **Main theorem in the form of the manuscript.** Let `δ > 0`, let `u` be Lipschitz and let `u - F₀ x`
be periodic with respect to the unit square. Then `S_δ(∇u)` is integrable over the square and its
integral is at least `S_δ(F₀)`. -/
theorem main_theorem (δ : ℝ) (hδ : 0 < δ) (F₀ : Mat) (u : Plane → Plane) (L : NNReal) (hu : LipschitzWith L u)
    (hper : ∀ (x : Plane) (n : Fin 2 → ℤ), u (x+shift n)-action F₀ (x+shift n) = u x-action F₀ x) :
    IntegrableOn (fun x => S δ (jacobian u x)) cell ∧ S δ F₀ ≤ ∫ x in cell, S δ (jacobian u x) := by
  have hφ : LipschitzWith (L+‖action F₀‖₊) (perPart F₀ u) := hu.sub (action F₀).lipschitz
  have e : deform F₀ (perPart F₀ u) = u := by funext x;unfold deform perPart;exact add_sub_cancel _ _
  have j := jacDeform F₀ hφ
  rw [e] at j
  have j' : (fun x => S δ (jacobian u x)) =ᵐ[μ] fun x => S δ (F₀+jacobian (perPart F₀ u) x) := by
    filter_upwards [j] with x h;rw [h]
  refine ⟨(SI δ F₀ hφ).congr j'.symm,?_⟩
  have := S_quasiconvex δ hδ F₀ (perPart F₀ u) hφ hper
  rwa [← integral_congr_ae j'] at this
#print axioms main_theorem
#print axioms X_eq_norm
#print axioms X_mul_Y
#print axioms cell_area
