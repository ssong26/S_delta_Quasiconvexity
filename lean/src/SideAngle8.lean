import SideSign8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
set_option maxHeartbeats 1400000 in
theorem sideAngle8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} {c ε β g C M : ℝ} (he : ε < c)
    (hg : 0 < g) (big : 12 ≤ g*C^2) (cp : 0 ≤ C)
    (hm : 0 < M) (bd : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    {z z' : Plane × Plane} (hz : z ∈ pairs8 u c ε β K) (hz' : z' ∈ pairs8 u c ε β K)
    (gap : g ≤ X (jacobian u z.1)-|Y (jacobian u z.1)|)
    (gap' : g ≤ X (jacobian u z'.1)-|Y (jacobian u z'.1)|)
    {e e' : Plane} {o : Bool} {F : Plane →L[ℝ] ℝ} {w : ℝ}
    (a : w/2 ≤ (if o then -(F e) else F e))
    (b : w/2 ≤ (if o then -(F e') else F e'))
    (l : dist e (rayDir z.1 z.2) ≤ 2*Real.sqrt (tilt u c z.1 z.2))
    (l' : dist e' (rayDir z'.1 z'.2) ≤ 2*Real.sqrt (tilt u c z'.1 z'.2))
    (h : dist z.1 z'.1 ≤ Real.sqrt (tilt u c z.1 z.2)+Real.sqrt (tilt u c z'.1 z'.2))
    (small : ‖F‖*((2+C+12/g*M)*(Real.sqrt (tilt u c z.1 z.2)+Real.sqrt (tilt u c z'.1 z'.2))) < w) :
    dist e e' ≤ (2+C+12/g*M)*(Real.sqrt (tilt u c z.1 z.2)+Real.sqrt (tilt u c z'.1 z'.2)) := by
  obtain ⟨v,t,hv,ht,sat,d⟩ := B2proof hs he hg big cp reg z hz gap
  obtain ⟨v',t',hv',ht',sat',d'⟩ := B2proof hs he hg big cp reg z' hz' gap'
  have j : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.mp hs).2
  have lip : dist (fderiv ℝ u z.1) (fderiv ℝ u z'.1) ≤ M*dist z.1 z'.1 := by
    rw [dist_eq_norm,dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => j.differentiable (by simp) y) (fun y _ => bd y) (mem_univ _) (mem_univ _)
  let S := Real.sqrt (tilt u c z.1 z.2)+Real.sqrt (tilt u c z'.1 z'.2)
  have v₁ : dist e v + dist e' v' ≤ (2+C)*S := by
    unfold S
    linarith [dist_triangle_right e v (rayDir z.1 z.2),dist_triangle_right e' v' (rayDir z'.1 z'.2),
      dist_nonneg (x := t) (y := rayDir (u z.1) (u z.2)),dist_nonneg (x := t') (y := rayDir (u z'.1) (u z'.2))]
  have v₂ := (topChoice8 hg gap hv ht hv' ht' sat sat').trans
    (mul_le_mul_of_nonneg_left (lip.trans (mul_le_mul_of_nonneg_left h hm.le)) (by positivity))
  rw [← mul_assoc] at v₂
  rw [add_mul] at small ⊢
  exact sameSide8 a b v₁ v₂ small
#print axioms sideAngle8
