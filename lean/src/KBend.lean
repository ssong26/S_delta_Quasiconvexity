import KEUpper
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

theorem levelBend {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) {s t b : Plane}
    (gap : |Y (jacobian u s)| < X (jacobian u s))
    (ht : ‖t‖ = 1) (hb : ‖b‖ = 1)
    (sat : fderiv ℝ u s t = X (jacobian u s) • b) :
    fderiv ℝ (fun x => X (jacobian u x)) s t = ⟪b,bend u s t⟫ := by
  let f := fun x => X (jacobian u x)
  let x := fun r : ℝ => s+r • t
  let g := fun r => ⟪b,fderiv ℝ u (x r) t⟫ - f (x r)
  have z : x 0 = s := by simp [x]
  have m : IsLocalMax g 0 := by
    apply Eventually.of_forall
    intro r
    change g r ≤ g 0
    have a := real_inner_le_norm b (fderiv ℝ u (x r) t)
    have d := (fderiv ℝ u (x r)).le_opNorm t
    rw [ht,mul_one] at d
    rw [hb,one_mul] at a
    unfold g f
    rw [z,sat,real_inner_smul_right,real_inner_self_eq_norm_sq,hb,one_pow,mul_one,sub_self]
    exact sub_nonpos.mpr (a.trans (d.trans (jacOp _)))
  have dx : HasDerivAt x t 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const t).const_add s
  have df : DifferentiableAt ℝ f (x 0) := z.symm ▸ (levelSmooth hs gap).differentiableAt one_ne_zero
  have h := (contDiff_infty_iff_fderiv.mp hs).2
  have v := (((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 dx).clm_apply
    (hasDerivAt_const (0:ℝ) t))
  have l := m.hasDerivAt_eq_zero (((hasDerivAt_const (0:ℝ) b).inner ℝ v).sub
    (df.hasFDerivAt.comp_hasDerivAt 0 dx))
  simp only [Function.comp_apply,z,map_zero,add_zero,inner_zero_left] at l
  exact (sub_eq_zero.mp l).symm

theorem nearUpper {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {c d H : ℝ} (hc : 0 < c) (hd : 0 < d) {s q w : Plane} (n : s ≠ q)
    (reg : X (jacobian u s) ≤ c) (tight : slack u c s q = 0)
    (sat : fderiv ℝ u s (rayDir s q) = c • rayDir (u s) (u q))
    (curv : ∀ r ∈ Ioo (0:ℝ) d, -H ≤ ⟪rayDir (u s) (u q),bend u (s+r • w) w⟫) :
    slack u c (s+d • w) q ≤ H*d^2/2 +
      c*(d^2*dist w (rayDir s q)^2/(2*(dist s q+d))) := by
  let b := rayDir (u s) (u q)
  have z := sub_eq_zero.mp tight
  have ne := dist_pos.mp ((mul_pos hc (dist_pos.mpr n)).trans_eq z)
  have hb : ‖b‖ = 1 := rayUnit ne
  have g := saturatedAdjoint hc ((jacOp (u := u) s).trans reg) (rayUnit n)
    (by rw [sat,norm_smul,rayUnit ne,mul_one,Real.norm_eq_abs,abs_of_pos hc]) w
  rw [sat,real_inner_smul_left,sq,mul_assoc] at g
  have a : ⟪b,fderiv ℝ u s w⟫ = c*⟪rayDir s q,w⟫ := mul_left_cancel₀ hc.ne' g
  have e : ⟪b,u s-u q⟫ = c*dist s q := by
    conv_lhs => rhs;rw [← rayScale (u s) (u q)]
    change ⟪b,dist (u s) (u q) • b⟫ = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hb,one_pow,mul_one,z]
  have j := projectedTaylor hs hd s w b curv
  rw [a] at j
  have l := supportUpper u c s q (s+d • w)
  unfold supportH at l
  rw [show u (s+d • w)-u q = (u (s+d • w)-u s)+(u s-u q) by abel,inner_add_right] at l
  unfold b at j e
  linarith [mul_le_mul_of_nonneg_left (axialDistance (w := w) hd n) hc.le]
#print axioms levelBend
#print axioms nearUpper
