import AwayChord8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
set_option maxHeartbeats 1000000 in
theorem awayGap8 {f : Plane → ℝ} {p s e t : Plane} {w δ K r : ℝ}
    (hK : 0 < K) (hw : 0 < w) (hp : 0 < dist p s) (hr : 0 ≤ r)
    (proj : p = s + (-dist p s) • e) (ht : ‖t‖ = 1)
    (quad : ∀ x, dist x s < δ → ‖f x-f s-fderiv ℝ f s (x-s)‖ ≤ K*dist x s^2)
    (err : |f s-f p-w*dist p s| ≤ w*dist p s/10)
    (angle : ‖fderiv ℝ f s‖ * dist e t ≤ w/10)
    (hδ : dist p s + r < δ) (small : K*(dist p s+r) ≤ w/10) :
    w*(dist p s+r)/2 ≤ f s-f (p-r • t) := by
  let d := dist p s
  let F := fderiv ℝ f s
  have ep : p-s = (-d) • e := sub_eq_iff_eq_add.mpr (by rw [add_comm];exact proj)
  have a := quad p (by linarith)
  rw [ep,map_smul,smul_eq_mul,Real.norm_eq_abs] at a
  have l : K*d ≤ w/10 := by unfold d; nlinarith
  have fe : 7*w/10 ≤ F e := by
    apply le_of_mul_le_mul_right _ hp
    unfold F
    unfold d at a l
    linarith [mul_pos hw hp,(abs_le.mp a).1,(abs_le.mp err).1,mul_le_mul_of_nonneg_right l hp.le]
  have ft : 6*w/10 ≤ F t := by
    have b := F.le_opNorm (e-t)
    rw [map_sub,Real.norm_eq_abs,← dist_eq_norm] at b
    have := (le_abs_self _).trans (b.trans angle)
    linarith
  have h : dist (p-r • t) s ≤ d+r := by
    have b := dist_triangle (p-r • t) p s
    rw [dist_eq_norm (p-r • t) p,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg hr,ht,mul_one,add_comm] at b
    exact b
  have b := quad (p-r • t) (h.trans_lt hδ)
  rw [sub_right_comm p (r • t) s,ep,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Real.norm_eq_abs] at b
  have v := (abs_le.mp b).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg h 2) hK.le)
  have j := mul_le_mul_of_nonneg_right small (add_nonneg hp.le hr)
  unfold F at fe ft
  unfold d at v
  nlinarith only [v,j,mul_pos hw hp,mul_le_mul_of_nonneg_right fe hp.le,mul_le_mul_of_nonneg_right ft hr]
#print axioms awayGap8
