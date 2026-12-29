import PostE1
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem normalDet8 {n T : Plane} (hn : ‖n‖ = 1) (ht : ⟪n,T⟫ = 0) (e : Plane) :
    |areaSign 0 T e| = |⟪n,e⟫| * ‖T‖ := by
  have a := frameDot hn T T
  rw [real_inner_self_eq_norm_sq,ht,zero_mul,zero_add] at a
  have b : |areaSign 0 n T| = ‖T‖ := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,pow_two]
    exact a.symm
  have h : areaSign 0 T e = -⟪n,e⟫*areaSign 0 n T := by
    have w := nsq n
    rw [hn,one_pow] at w
    simp only [dot,areaSign,PiLp.zero_apply,sub_zero] at ht ⊢
    linear_combination (T 0*e 1-T 1*e 0) * w + (n 0*e 1-n 1*e 0)*ht
  rw [h,abs_mul,abs_neg,b]

theorem fixedArea8 {σ : ℝ → Plane} {S H : Set Plane} {e : Plane} {A : ℝ → ℝ}
    (ms : MeasurableSet S) (cover : H ⊆ rayMap σ (fun _ => e) '' S)
    (data : ∀ x ∈ S, DifferentiableAt ℝ σ (x 0) ∧
      ∃ n : Plane, ‖n‖ = 1 ∧ ⟪n,deriv σ (x 0)⟫ = 0 ∧ |⟪n,e⟫| ≤ 2*A (x 0)) :
    volume H ≤ ∫⁻ x in S, ENNReal.ofReal (2*A (x 0)*‖deriv σ (x 0)‖) := by
  let F := rayMap σ (fun _ => e)
  have jac (x : Plane) (m : x ∈ S) : DifferentiableAt ℝ F x ∧
      |(fderiv ℝ F x).det| ≤ 2*A (x 0)*‖deriv σ (x 0)‖ := by
    obtain ⟨h,n,u,t,d⟩ := data x m
    have l := rayJac h.hasDerivAt (hasDerivAt_const (x 0) e) (x 1)
    dsimp only at l
    rw [show pair (x 0) (x 1) = x by ext i;fin_cases i <;> rfl] at l
    refine ⟨l.1,?_⟩
    unfold F
    rw [l.2,show areaSign 0 0 e = 0 by simp [areaSign],mul_zero,add_zero,normalDet8 u t]
    exact mul_le_mul_of_nonneg_right d (norm_nonneg _)
  refine (measure_mono cover).trans ((addHaar_image_le_lintegral_abs_det_fderiv volume ms
    (fun x m => (jac x m).1.hasFDerivAt.hasFDerivWithinAt)).trans ?_)
  exact setLIntegral_mono' ms (fun x m => ENNReal.ofReal_le_ofReal (jac x m).2)
#print axioms normalDet8
#print axioms fixedArea8
