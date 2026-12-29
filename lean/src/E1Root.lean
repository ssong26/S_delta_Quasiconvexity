import E1Unique
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem uniqueRay8 {f : Plane → ℝ} {p s y e : Plane} {a b K R : ℝ}
    (he : ‖e‖ = 1) (ha : |a| ≤ R) (hb : |b| ≤ R)
    (p₁ : p = s+a • e) (p₂ : p = y+b • e) (lev : f y = f s)
    (kp : 0 ≤ K)
    (quad : ∀ x, dist x s ≤ 2*R → ‖f x-f s-fderiv ℝ f s (x-s)‖ ≤ K*dist x s^2)
    (loss : 3*K*R*dist p s < f s-f p) : y = s := by
  by_contra n
  have sub : y-s = (a-b) • e := by rw [sub_smul,eq_sub_iff_add_eq'.mpr p₁.symm,
    eq_sub_iff_add_eq'.mpr p₂.symm];abel
  have dy : dist y s = |a-b| := by rw [dist_eq_norm,sub,norm_smul,he,mul_one,Real.norm_eq_abs]
  have dp : dist p s = |a| := by rw [p₁,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs]
  have hr : 0 ≤ R := (abs_nonneg a).trans ha
  have h : dist y s ≤ 2*R := by rw [dy];linarith [abs_sub a b]
  have l := quad y h
  rw [lev,sub_self,zero_sub,norm_neg,sub,map_smul,smul_eq_mul,Real.norm_eq_abs,abs_mul,← dy] at l
  have j : |fderiv ℝ f s e| ≤ K*dist y s := by
    apply le_of_mul_le_mul_left _ (dist_pos.mpr n)
    linarith
  have w := quad p (by linarith)
  rw [show p-s = a • e by rw [p₁,add_sub_cancel_left],map_smul,smul_eq_mul,Real.norm_eq_abs] at w
  have k : |a*fderiv ℝ f s e| ≤ dist p s*(K*(2*R)) := by
    rw [abs_mul,← dp]
    exact mul_le_mul_of_nonneg_left (j.trans (mul_le_mul_of_nonneg_left h kp)) dist_nonneg
  have l₁ := mul_le_mul_of_nonneg_left (show dist p s ≤ R by linarith)
    (mul_nonneg kp (dist_nonneg (x := p) (y := s)))
  linarith [(abs_le.mp w).1,(abs_le.mp k).1]
#print axioms uniqueRay8
