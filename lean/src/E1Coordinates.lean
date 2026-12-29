import E1Ray
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem coordinates8 {f : Plane → ℝ} (hf : Continuous f) {p e : Plane}
    (he : ‖e‖ = 1) {c m K R Λ C : ℝ} (b : f p < c) (hm : 0 < m) (hK : 0 ≤ K)
    (hR : 0 < R) (hl : 0 < Λ) (big : 8/m ≤ C)
    (upper : c-f p ≤ R^2)
    (α ψ : Plane → ℝ) :
    let d := 4/m*R/Λ
    let a := |fderiv ℝ f p e|
    (∀ x, dist x p ≤ d → ‖f x-f p-fderiv ℝ f p (x-p)‖ ≤ K*dist x p^2) →
    m*Λ*R/2 ≤ a → K*d ≤ m*Λ*R/100 →
    (∀ s, f s = c → dist p s ≤ d →
      Λ*R/2 ≤ α s ∧ m*α s ≤ ψ s ∧ ψ s ≤ C*α s ∧ |a-ψ s| ≤ m*Λ*R/100) →
    ∃ (s : Plane) (o : Bool), f s = c ∧
      p = s + (if o then dist p s else -dist p s) • e ∧
      m*α s ≤ ψ s ∧ ψ s ≤ C*α s ∧
      |c-f p-ψ s*dist p s| ≤ ψ s*dist p s/10 ∧
      dist p s ≤ C*R/Λ ∧ dist p s ≤ C*α s/Λ^2 ∧ Λ*R/2 ≤ α s := by
  intro d a quad slope small reg
  have dp : 0 < d := by unfold d;positivity
  have cp : 0 < C := lt_of_lt_of_le (by positivity) big
  have cross : c-f p ≤ (a-K*d)*d := by
    refine upper.trans ?_
    have eq : R^2 = (m*Λ*R/4)*d := by unfold d;field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 < m*Λ*R by positivity]) dp.le
  obtain ⟨s,o,l,h,q,w⟩ := transverseRoot8 hf he dp hK b quad cross
  obtain ⟨x,y,z,k⟩ := reg s l h
  refine ⟨s,o,l,q,y,z,?_,h.trans ?_,h.trans ?_,x⟩
  · have u := abs_le.mp w
    have v := abs_le.mp k
    have r := dist_nonneg (x := p) (y := s)
    have g : m*Λ*R/2 ≤ ψ s := by linarith [mul_le_mul_of_nonneg_left x hm.le]
    have j : 0 < m*Λ*R := by positivity
    rw [abs_le]
    unfold a at *
    constructor <;> linarith [u.1,u.2,mul_le_mul_of_nonneg_right v.1 r,
      mul_le_mul_of_nonneg_right v.2 r,mul_le_mul_of_nonneg_right small r,
      mul_le_mul_of_nonneg_right g r,mul_nonneg j.le r]
  · unfold d
    have u : 4/m ≤ C := (div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) hm.le).trans big
    gcongr
  · calc
      d = (8/m)*(Λ*R/2)/Λ^2 := by unfold d;field_simp;ring
      _ ≤ _ := by gcongr
#print axioms coordinates8
