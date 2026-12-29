import CInt
open MeasureTheory Filter Topology
noncomputable section
namespace Morrey
def anti (A : Mat) := pair (A 0 0-A 1 1) (A 1 0+A 0 1)
theorem antiNorm (A : Mat) : ‖anti A‖ = 2*R A := by
  have e := nsq (anti A)
  change ‖anti A‖^2 = (A 0 0-A 1 1)^2+(A 1 0+A 0 1)^2 at e
  nlinarith [norm_nonneg (anti A),(nn A).2,(squares A).2]
theorem antiC : Continuous anti := by
  have c (i j : Fin 2) : Continuous (fun A : Mat => A i j) := continuous_apply_apply i j
  unfold anti pair
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop
theorem antiMean (A : Mat) (φ : Plane → Plane) {K : NNReal}
    (hl : LipschitzWith K φ) (hp : Periodic2 φ) :
    (∫ x, anti (A+jacobian φ x) ∂μ) = anti A := by
  let f := W (row A 0) (component φ 0)
  let g := W (row A 1) (component φ 1)
  have hf := componentLip hl 0
  have hg := componentLip hl 1
  have h (i : Fin 2) : Per (component φ i) := fun x n => by unfold component;rw [hp]
  have u := affineLip (row A 0) hf
  have v := affineLip (row A 1) hg
  have e : (∫ x, anti (A+jacobian φ x) ∂μ) = ∫ x, anti (J f g x) ∂μ :=
    integral_congr_ae ((jacEq A hl).mono fun x hx => congrArg anti hx)
  have hi : Integrable (fun x => anti (J f g x)) μ :=
    (jetI A hl antiC).congr ((jacEq A hl).mono fun x hx => congrArg anti hx)
  rw [e]
  ext i
  let π : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  change π (∫ x, anti (J f g x) ∂μ) = π (anti A)
  rw [← π.integral_comp_comm hi]
  fin_cases i
  · change (∫ x, der f e0 x - der g e1 x ∂μ) = A 0 0-A 1 1
    unfold f g
    rw [integral_sub (di u _) (di v _),linearMean _ _ hf (h 0),linearMean _ _ hg (h 1)]
    simp [dot,row,e0,e1,pair]
  · change (∫ x, der g e0 x + der f e1 x ∂μ) = A 1 0+A 0 1
    unfold f g
    rw [integral_add (di v _) (di u _),linearMean _ _ hg (h 1),linearMean _ _ hf (h 0)]
    simp [dot,row,e0,e1,pair]
theorem ellQC (d : ℝ) (hd : 0 < d) (A : Mat) (φ : Plane → Plane) {K : NNReal}
    (hl : LipschitzWith K φ) (hp : Periodic2 φ) :
    ellD d A ≤ ∫ x, ellD d (A+jacobian φ x) ∂μ := by
  have eq (B : Mat) : ellD d B = d*(‖anti B‖-d) := by
    rw [antiNorm]; unfold ellD ell X Y; ring
  simp_rw [eq]
  rw [integral_const_mul,integral_sub (jetI A hl antiC).norm (integrable_const _),mass]
  apply mul_le_mul_of_nonneg_left _ hd.le
  refine sub_le_sub ?_ le_rfl
  exact (congrArg norm (antiMean A φ hl hp).symm).le.trans (norm_integral_le_integral_norm _)

#print axioms antiNorm
#print axioms antiC
#print axioms antiMean
#print axioms ellQC
