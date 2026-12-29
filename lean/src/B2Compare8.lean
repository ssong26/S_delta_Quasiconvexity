import B2Stage
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem compareTop8 {u : Plane → Plane} {s p t b v w : Plane} {g : ℝ}
    (hg : 0 < g) (gap : g ≤ X (jacobian u s)-|Y (jacobian u s)|)
    (ht : ‖t‖ = 1) (hb : ‖b‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (sat : fderiv ℝ u s t = X (jacobian u s) • b)
    (sat' : fderiv ℝ u p v = X (jacobian u p) • w)
    (sign : 0 ≤ ⟪t,v⟫) :
    dist t v + dist b w ≤ 12/g*dist (fderiv ℝ u s) (fderiv ℝ u p) := by
  let D := fderiv ℝ u s-fderiv ℝ u p
  let d := dist t v + dist b w
  have j := angleBound8 hg gap le_rfl ht hb hv hw sat sign
  have r := real_inner_le_norm b (fderiv ℝ u p t)
  rw [hb,one_mul] at r
  have y := (fderiv ℝ u p).le_opNorm t
  rw [ht,mul_one] at y
  have a := r.trans (y.trans (jacOp _))
  have l : ⟪b,D t⟫-⟪w,D v⟫ ≤ ‖D‖*d := by
    have x := (real_inner_le_norm b (D (t-v))).trans
      (mul_le_mul_of_nonneg_left (D.le_opNorm (t-v)) (norm_nonneg _))
    have z := (real_inner_le_norm (b-w) (D v)).trans
      (mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg _))
    rw [hb,map_sub,inner_sub_right] at x
    rw [hv,inner_sub_left] at z
    unfold d;rw [dist_eq_norm,dist_eq_norm];linarith
  have eq : ⟪b,D t⟫-⟪w,D v⟫ =
      X (jacobian u s)-⟪w,fderiv ℝ u s v⟫+(X (jacobian u p)-⟪b,fderiv ℝ u p t⟫) := by
    simp only [D,ContinuousLinearMap.sub_apply,inner_sub_right,sat,sat',real_inner_smul_right,
      real_inner_self_eq_norm_sq,hb,hw];ring
  have bd : g*d^2 ≤ 12*(‖D‖*d) := by
    rw [eq] at l
    change g*d^2 ≤ _ at j
    linarith
  have q : dist t v + dist b w ≤ d := le_rfl
  rw [dist_eq_norm (fderiv ℝ u s)]
  by_cases pos : 0 < d
  · refine q.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hg]
    apply le_of_mul_le_mul_right _ pos
    linarith only [bd]
  · exact (q.trans (not_lt.mp pos)).trans (by positivity)
#print axioms compareTop8


theorem topChoice8 {u : Plane → Plane} {s p t b v w : Plane} {g : ℝ}
    (hg : 0 < g) (gap : g ≤ X (jacobian u s)-|Y (jacobian u s)|)
    (ht : ‖t‖ = 1) (hb : ‖b‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (sat : fderiv ℝ u s t = X (jacobian u s) • b)
    (sat' : fderiv ℝ u p v = X (jacobian u p) • w) :
    min (dist t v) (dist t (-v)) ≤ 12/g*dist (fderiv ℝ u s) (fderiv ℝ u p) := by
  rcases le_total 0 ⟪t,v⟫ with h|h
  · exact min_le_of_left_le ((le_add_of_nonneg_right dist_nonneg).trans
      (compareTop8 hg gap ht hb hv hw sat sat' h))
  · have j := compareTop8 hg gap ht hb (v := -v) (w := -w)
      (by rwa [norm_neg]) (by rwa [norm_neg]) sat
      (by rw [map_neg,sat',smul_neg]) (by rw [inner_neg_right];linarith)
    exact min_le_of_right_le ((le_add_of_nonneg_right dist_nonneg).trans j)
#print axioms topChoice8
