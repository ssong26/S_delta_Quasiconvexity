import TowardDrop8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem towardLinear8 {F : Plane → Plane →L[ℝ] Plane} {t b p : Plane} {M d : ℝ}
    (ht : ‖t‖ = 1) (hb : ‖b‖ = 1)
    (quad : ∀ x, dist x p ≤ d → ‖F x-F p-fderiv ℝ F p (x-p)‖ ≤ M*d^2) :
    ∃ L : ℝ, ∀ r ∈ Icc 0 d, |⟪b,F (p-r • t) t⟫-⟪b,F p t⟫-r*L| ≤ M*d^2 := by
  refine ⟨-⟪b,fderiv ℝ F p t t⟫,?_⟩
  intro r hr
  have h : dist (p-r • t) p ≤ d := by
    rw [dist_self_sub_left,norm_smul,ht,mul_one,Real.norm_of_nonneg hr.1];exact hr.2
  let A := F (p-r • t)-F p-fderiv ℝ F p (p-r • t-p)
  have v := norm_inner_le_norm (𝕜 := ℝ) b (A t)
  rw [hb,one_mul,Real.norm_eq_abs] at v
  have a : |⟪b,A t⟫| ≤ M*d^2 := v.trans ((A.le_opNorm t).trans (by rw [ht,mul_one];exact quad _ h))
  unfold A at a
  rw [show p-r • t-p = -(r • t) by abel,map_neg,map_smul] at a
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply,inner_sub_right,inner_neg_right,real_inner_smul_right] at a
  rwa [mul_neg]
#print axioms towardLinear8

theorem towardScalar8 {g : ℝ → ℝ} {M d c G D L : ℝ} (hd : 0 < d)
    (small : 16*(M*d^2) ≤ G) (hp : 0 ≤ G)
    (init : g 0 = c-G) (endpt : g d ≤ c+G/8)
    (lin : ∀ r ∈ Icc 0 d, |g r-g 0-r*L| ≤ M*d^2)
    (le : D ≤ d) (r : ℝ) (hr : r ∈ Ioo 0 D) :
    g r+g (D-r) ≤ 2*c-G/2 := by
  have a := (abs_le.mp (lin r ⟨hr.1.le,hr.2.le.trans le⟩)).2
  have b := (abs_le.mp (lin (D-r) ⟨sub_nonneg.mpr hr.2.le,by linarith [hr.1]⟩)).2
  have l : D*L ≤ G+G/8+M*d^2 := by
    have j := abs_le.mp (lin d ⟨hd.le,le_rfl⟩)
    rcases le_total 0 L with h|h
    · linarith [mul_le_mul_of_nonneg_right le h]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (hr.1.trans hr.2).le h]
  linarith
#print axioms towardScalar8
