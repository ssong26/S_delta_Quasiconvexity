import Support8
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem B3proof {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} {c ε β C : ℝ} (hc : 0 < c) (e : ε < c)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c) (big : Real.sqrt (2*c) ≤ C)
    (z : Plane × Plane) (m : z ∈ pairs8 u c ε β K) :
    fderiv ℝ (supportH u c z.1 z.2) z.1 (rayDir z.1 z.2) = tilt u c z.1 z.2 ∧
    ‖fderiv ℝ (supportH u c z.1 z.2) z.1‖ ≤ C*Real.sqrt (tilt u c z.1 z.2) := by
  obtain ⟨n,v⟩ := pair8Nonzero e m
  constructor
  · rw [support8Deriv hs c n,real_inner_self_eq_norm_sq,rayUnit n,one_pow,mul_one];rfl
  · have a : fderiv ℝ (supportH u c z.1 z.2) z.1 = linearSupport u c z.1 z.2 z.1 :=
      ContinuousLinearMap.ext (support8Deriv hs c n)
    rw [a]
    exact (gradient8 hc ((jacOp _).trans (reg _ m.1.1.1.1)) (rayUnit v) (rayUnit n)).trans
      (mul_le_mul_of_nonneg_right big (Real.sqrt_nonneg _))

theorem hessian8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) (c : ℝ) (p q x v : Plane)
    (n : x ≠ q) :
    fderiv ℝ (fderiv ℝ (supportH u c p q)) x v v =
      c/dist x q*(‖v‖^2-⟪rayDir x q,v⟫^2) -
        ⟪rayDir (u p) (u q),bend u x v⟫ := by
  let l := fun t : ℝ => x+t • v
  have dx : HasDerivAt l v 0 := by simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have z : l 0 = x := by simp [l]
  have a : DifferentiableAt ℝ (fun y => dist y q) (l 0) :=
    differentiableAt_id.dist ℝ (differentiableAt_const q) (z.symm ▸ n)
  have d := a.hasFDerivAt
  rw [distDerivative (show l 0 ≠ q by rwa [z])] at d
  have b := d.comp_hasDerivAt (l := fun y => dist y q) 0 dx
  have N : dist (l 0) q ≠ 0 := (dist_pos.mpr (by rwa [z])).ne'
  have r := (b.inv N).smul (dx.sub_const q)
  have u₁ : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.mp hs).2
  have t := (((u₁.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 dx).clm_apply
    (hasDerivAt_const (0:ℝ) v))
  have j := ((r.inner ℝ (hasDerivAt_const (0:ℝ) v)).const_mul c).sub
    ((hasDerivAt_const (0:ℝ) (rayDir (u p) (u q))).inner ℝ t)
  have g : ContDiffAt ℝ 2 (supportH u c p q) (l 0) := by
    have w : ContDiffAt ℝ 2 (fun y : Plane => y-q) (l 0) := by fun_prop
    have y := w.norm ℝ (sub_ne_zero.mpr (show l 0 ≠ q by rwa [z]))
    unfold supportH
    simp only [dist_eq_norm]
    exact (contDiffAt_const.mul y).sub (contDiffAt_const.inner ℝ
      ((hs.of_le (by simp) : ContDiff ℝ 2 u).contDiffAt.sub contDiffAt_const))
  have g' := (g.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have i := (g'.hasFDerivAt.comp_hasDerivAt 0 dx).clm_apply (hasDerivAt_const (0:ℝ) v)
  have eq := i.unique (j.congr_of_eventuallyEq (by
    filter_upwards [dx.continuousAt.eventually_ne (show l 0 ≠ q by rwa [z])] with y hy
    exact support8Deriv hs c hy v))
  simp only [Function.comp_apply,z,map_zero,add_zero] at eq
  rw [eq]
  simp only [Pi.inv_apply,Function.comp_apply,z,add_zero,inner_zero_right,inner_zero_left,zero_add,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,innerSL_apply_apply,bend]
  rw [← rayScale x q,real_inner_smul_left]
  rw [z] at N
  field_simp
  ring
#print axioms B3proof
#print axioms hessian8


