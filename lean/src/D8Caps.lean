import D8Local
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem twoCaps8 {u : Plane → Plane} {v w p x q : Plane} {g c C G : ℝ}
    (hg : 0 < g) (hp : 0 ≤ C) (big : 24 ≤ g*C^2) (pos : 0 < G)
    (gap : g ≤ X (jacobian u p)-|Y (jacobian u p)|) (xc : X (jacobian u p) ≤ c)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (sat : fderiv ℝ u p v = X (jacobian u p) • w)
    (n : x ≠ q) (a : u x ≠ u q) (l : tilt u c x q ≤ G)
    (d : dist (fderiv ℝ u x) (fderiv ℝ u p) ≤ G) :
    dist (rayDir x q) v ≤ C*Real.sqrt G ∨ dist (rayDir x q) (-v) ≤ C*Real.sqrt G := by
  let t := rayDir x q
  let b := rayDir (u x) (u q)
  have ht : ‖t‖ = 1 := rayUnit n
  have hb : ‖b‖ = 1 := rayUnit a
  have z := real_inner_le_norm b ((fderiv ℝ u x-fderiv ℝ u p) t)
  have y := (fderiv ℝ u x-fderiv ℝ u p).le_opNorm t
  rw [ht,mul_one] at y
  rw [hb,one_mul] at z
  have j := z.trans (y.trans (by rw [← dist_eq_norm]))
  rw [ContinuousLinearMap.sub_apply,inner_sub_right] at j
  change c-⟪b,fderiv ℝ u x t⟫ ≤ G at l
  have aux (v w : Plane) (h : ‖v‖ = 1) (k : ‖w‖ = 1)
      (s : fderiv ℝ u p v = X (jacobian u p) • w) (e : 0 ≤ ⟪v,t⟫) :
      dist t v ≤ C*Real.sqrt G := by
    have r := angleBound8 hg gap xc h k ht hb s e
    rw [dist_comm,← sq_le_sq₀ dist_nonneg (by positivity),mul_pow,Real.sq_sqrt pos.le]
    apply le_of_mul_le_mul_left _ hg
    have f := pow_le_pow_left₀ (dist_nonneg (x := v) (y := t))
      (le_add_of_nonneg_right (dist_nonneg (x := w) (y := b))) 2
    linarith only [mul_le_mul_of_nonneg_left f hg.le,r,j,d,l,mul_le_mul_of_nonneg_right big pos.le]
  rcases le_total 0 ⟪v,t⟫ with e|e
  · exact Or.inl (aux v w hv hw sat e)
  · exact Or.inr (aux (-v) (-w) (by simpa using hv) (by simpa using hw)
      (by rw [map_neg,sat,smul_neg]) (by rw [inner_neg_left];exact neg_nonneg.mpr e))
#print axioms twoCaps8
