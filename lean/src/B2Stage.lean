import GammaTau
import B4Stage
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem angleScalar8 {a b d e x y c : ℝ} (ax : a*a+d*d = 1) (by' : b*b+e*e = 1)
    (ha : 0 ≤ a) (xc : x ≤ c) :
    (x-|y|)*(1-a*b) ≤ c-(b*(x*a)+e*(y*d)) ∧
    0 ≤ 1-a*b ∧ 1-a ≤ 1-a*b ∧ 1-b ≤ 2*(1-a*b) := by
  have u : a ≤ 1 := by nlinarith [sq_nonneg d]
  have v : |b| ≤ 1 := by nlinarith [sq_abs b,sq_nonneg e]
  have t : |e*d| ≤ 1-a*b := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (d-e),sq_nonneg (d+e)]
  have s : y*(e*d) ≤ |y| *(1-a*b) := (le_abs_self (y*(e*d))).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left t (abs_nonneg y))
  have j := (abs_le.mp v).2
  exact ⟨by linarith, (abs_nonneg _).trans t, by nlinarith, by nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp v).1 (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left j ha]⟩

theorem angleBound8 {u : Plane → Plane} {p v w t b : Plane} {c g : ℝ}
    (hg : 0 < g) (gap : g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (xc : X (jacobian u p) ≤ c)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : ‖t‖ = 1) (hb : ‖b‖ = 1)
    (sat : fderiv ℝ u p v = X (jacobian u p) • w)
    (sign : 0 ≤ ⟪v,t⟫) :
    g*(dist v t+dist w b)^2 ≤ 12*(c-⟪b,fderiv ℝ u p t⟫) := by
  have x : 0 < X (jacobian u p) := by linarith [abs_nonneg (Y (jacobian u p))]
  have z := saturatedAdjoint x (jacOp (u := u) p) hv
    (by rw [sat,norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos x]) t
  rw [sat,real_inner_smul_left,sq,mul_assoc] at z
  have f := mul_left_cancel₀ x.ne' z
  have a := (frameDot hv t t).symm
  have d := (frameDot hw b b).symm
  rw [real_inner_self_eq_norm_sq,ht,one_pow] at a
  rw [real_inner_self_eq_norm_sq,hb,one_pow] at d
  obtain ⟨k,n,l,r⟩ := angleScalar8 (y := Y (jacobian u p)) a d sign xc
  rw [frameDot hw b _,f,← nearRatio x rfl sat t]
  have h : (dist v t+dist w b)^2 ≤ 12*(1-⟪v,t⟫*⟪w,b⟫) := by
    have j : dist v t^2 = 2*(1-⟪v,t⟫) := by
      rw [dist_eq_norm,norm_sub_sq_real,hv,ht];ring
    have y : dist w b^2 = 2*(1-⟪w,b⟫) := by
      rw [dist_eq_norm,norm_sub_sq_real,hw,hb];ring
    nlinarith [sq_nonneg (dist v t-dist w b)]
  linarith only [k,mul_le_mul_of_nonneg_left h hg.le,mul_le_mul_of_nonneg_right gap n]
#print axioms angleScalar8
#print axioms angleBound8


theorem B2proof {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) {K : Set Plane}
    {c ε β C g : ℝ} (e : ε < c) (hg : 0 < g) (big : 12 ≤ g*C^2) (cp : 0 ≤ C)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (z : Plane × Plane) (m : z ∈ pairs8 u c ε β K)
    (gap : g ≤ X (jacobian u z.1)-|Y (jacobian u z.1)|) :
    ∃ v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      fderiv ℝ u z.1 v = X (jacobian u z.1) • w ∧
      dist v (rayDir z.1 z.2)+dist w (rayDir (u z.1) (u z.2)) ≤ C*Real.sqrt (tilt u c z.1 z.2) := by
  obtain ⟨n,h⟩ := pair8Nonzero e m
  have x : 0 < X (jacobian u z.1) := by linarith [abs_nonneg (Y (jacobian u z.1))]
  obtain ⟨τ,j⟩ := smoothTau hs (show |Y (jacobian u z.1)| < X (jacobian u z.1) by linarith)
  obtain ⟨_,a,b⟩ := j.self_of_nhds
  obtain ⟨v,hv,sat,sign⟩ : ∃ v : Plane, ‖v‖ = 1 ∧ ‖fderiv ℝ u z.1 v‖ = X (jacobian u z.1) ∧
      0 ≤ ⟪v,rayDir z.1 z.2⟫ := by
    rcases le_total 0 ⟪τ z.1,rayDir z.1 z.2⟫ with l|l
    · exact ⟨_,a,b,l⟩
    · exact ⟨-τ z.1,by simp [a],by simp [b],by rw [inner_neg_left];exact neg_nonneg.mpr l⟩
  let w := (X (jacobian u z.1))⁻¹ • fderiv ℝ u z.1 v
  have hw : ‖w‖ = 1 := by
    unfold w; rw [norm_smul,sat,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr x),inv_mul_cancel₀ x.ne']
  have f : fderiv ℝ u z.1 v = X (jacobian u z.1) • w := (smul_inv_smul₀ x.ne' _).symm
  have y := angleBound8 hg gap (reg _ m.1.1.1.1) hv hw (rayUnit n) (rayUnit h) f sign
  refine ⟨v,w,hv,hw,f,?_⟩
  have p : 0 ≤ tilt u c z.1 z.2 := by
    unfold tilt
    exact nonneg_of_mul_nonneg_right (le_trans (by positivity) y) (by norm_num)
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt p]
  apply le_of_mul_le_mul_left _ hg
  rw [← mul_assoc]
  exact y.trans (mul_le_mul_of_nonneg_right big p)
#print axioms B2proof

