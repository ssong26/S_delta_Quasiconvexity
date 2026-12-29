import EPacking
open Set MeasureTheory Metric
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {β : ℝ}

theorem uniformChord (hu : ContDiff ℝ 1 u) (hb : 0 < β) :
    ∃ r > 0, ∀ p ∈ cell, ∀ c, X (jacobian u p) ≤ c-β →
      ∀ z, dist z p ≤ r → dist (u z) (u p) ≤ (c-β/2)*dist z p := by
  obtain ⟨M,hM⟩ := (isBounded_iff_subset_closedBall (0 : Plane)).mp compactCell.isBounded
  have h := (isCompact_closedBall (0 : Plane) (M+1)).uniformContinuousOn_of_continuous
    (hu.continuous_fderiv one_ne_zero).norm.continuousOn
  obtain ⟨δ,hd,b⟩ := Metric.uniformContinuousOn_iff.mp h _ (half_pos hb)
  let r := min (δ/2) 1
  have hr : 0 < r := lt_min (half_pos hd) one_pos
  refine ⟨r,hr,fun p hp c hx z hz => ?_⟩
  have bound (y) (hy : y ∈ closedBall p r) : ‖fderiv ℝ u y‖ ≤ c-β/2 := by
    have t := mem_closedBall.mp (hM hp)
    have l := mem_closedBall.mp hy
    have a := b y (mem_closedBall.mpr (by linarith [dist_triangle y p 0,show r ≤ 1 from min_le_right _ _]))
      p (mem_closedBall.mpr (by linarith)) (by linarith [show r ≤ δ/2 from min_le_left _ _])
    rw [Real.dist_eq] at a
    linarith [(abs_lt.mp a).2,jacOp (u := u) p]
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hu.differentiable one_ne_zero x) bound (mem_closedBall_self hr.le) (mem_closedBall.mpr hz)

theorem toward {p q e v : Plane} {t : ℝ}
    (hv : ‖v‖ = 1) (hvq : p + dist q p • v = q) (ht : 0 ≤ t) (hl : t ≤ dist q p) :
    dist (p+t • e) q ≤ t*dist v e + (dist q p - t) := by
  apply (dist_triangle _ (p+t • v) _).trans
  have a : dist (p+t • e) (p+t • v) = t*dist v e := by
    rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg ht,dist_comm]
  have b : dist (p+t • v) q = dist q p - t := by
    conv => lhs;rhs;rw [← hvq]
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,hv,mul_one,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  rw [a,b]

theorem directionalGap {K : Set Plane} {p q e v : Plane} {c B t ε D : ℝ}
    (hk : allowed u c K) (hq : q ∈ K) (hD : dist q p ≤ D)
    (bad : c*dist p q - dist (u p) (u q) < ε*dist p q)
    (hc : 0 < c) (hB : c ≤ B) (hb : 0 < β) (he : 0 < ε)
    (hv : ‖v‖ = 1) (hvq : p + dist q p • v = q)
    (net : dist v e < β/(4*B)) (ht : 0 ≤ t) (hl : t ≤ dist q p)
    (step : 4*D/β*ε ≤ t)
    (chord : dist (u (p+t • e)) (u p) ≤ (c-β/2)*t) : p+t • e ∉ K := by
  intro a
  have w := hk.2.2.dist_le_mul _ a _ hq
  rw [Real.coe_toNNReal _ hc.le] at w
  have b := w.trans (mul_le_mul_of_nonneg_left (toward hv hvq ht hl) hc.le)
  have n := (lt_div_iff₀ (by linarith : 0 < 4*B)).mp net
  have m : c*dist v e ≤ β/4 := by nlinarith [dist_nonneg (x := v) (y := e)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at step
  rw [dist_comm p q] at bad
  linarith [mul_le_mul_of_nonneg_left m ht,mul_le_mul_of_nonneg_left hD he.le,
    dist_triangle (u p) (u (p+t • e)) (u q),dist_comm (u p) (u (p+t • e))]
#print axioms uniformChord
#print axioms toward
#print axioms directionalGap
