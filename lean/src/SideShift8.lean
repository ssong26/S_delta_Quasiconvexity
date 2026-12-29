import AwayDrop8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem sideShift8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {p q x y : Plane} {c M D : ℝ} (hc : 0 < c) (hm : 0 < M)
    (n : p ≠ q) (v : u p ≠ u q) (nx : x ≠ q) (eq : rayDir x q = rayDir p q)
    (dx : dist x p ≤ D) (dy : dist y p ≤ D)
    (bd : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M) :
    supportH u c p q y ≤ supportH u c p q x +
      (‖fderiv ℝ (supportH u c p q) p‖ + M*D)*dist y x +
        c*(dist y x^2/(2*dist x q)) := by
  let F := fderiv ℝ u
  let b := rayDir (u p) (u q)
  have j : ContDiff ℝ ∞ F := (contDiff_infty_iff_fderiv.mp hs).2
  have h : ‖(u y-F p y)-(u x-F p x)‖ ≤ M*D*‖y-x‖ := by
    apply (convex_closedBall p D).norm_image_sub_le_of_norm_fderiv_le
      (f := fun z => u z - F p z) (fun z _ => (hs.differentiable (by simp) z).sub
        (F p).differentiableAt) _ (mem_closedBall.mpr dx) (mem_closedBall.mpr dy)
    intro z hz
    rw [fderiv_fun_sub (hs.differentiable (by simp) z) (F p).differentiableAt,
      ContinuousLinearMap.fderiv]
    have a : ‖F z-F p‖ ≤ M*‖z-p‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun t _ => j.differentiable (by simp) t) (fun t _ => bd t) (mem_univ _) (mem_univ _)
    rw [← dist_eq_norm z p] at a
    exact a.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hm.le)
  have t := real_inner_le_norm b ((u x-F p x)-(u y-F p y))
  rw [show ‖b‖ = 1 from rayUnit v,one_mul,norm_sub_rev] at t
  have a := t.trans h
  simp only [inner_sub_right,← dist_eq_norm] at a
  have d := (le_abs_self _).trans ((fderiv ℝ (supportH u c p q) p).le_opNorm (y-x))
  rw [support8Deriv hs c n,map_sub,inner_sub_right (rayDir (u p) (u q)),← dist_eq_norm] at d
  have e := distQuadratic x q y nx
  rw [eq] at e
  unfold supportH at d ⊢
  rw [inner_sub_right,inner_sub_right]
  unfold b F at a
  linarith only [a,d,mul_le_mul_of_nonneg_left e hc.le]
#print axioms sideShift8
