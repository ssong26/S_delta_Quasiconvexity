import AwayUniform8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem radialDrop8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {p q : Plane} (n : p ≠ q) (v : u p ≠ u q) {D w c : ℝ}
    (hd : 0 < D) (le : D ≤ dist p q)
    (gap : ∀ r ∈ Ioo 0 D, w*r/2 ≤ gap8 u c (p-r • rayDir p q)) :
    supportH u c p q (p-D • rayDir p q) ≤ slack u c p q - w*D^2/4 := by
  let t := rayDir p q
  let b := rayDir (u p) (u q)
  let f := fun r : ℝ => ⟪b,u p-u (p-r • t)⟫
  let g := fun r : ℝ => ⟪b,fderiv ℝ u (p-r • t) t⟫
  have df (r) : HasDerivAt f (g r) r := by
    have a : HasDerivAt (fun y : ℝ => p-y • t) (-t) r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const t).const_sub p
    have j := (hasDerivAt_const r b).inner ℝ
      ((((hs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r a).const_sub (u p))
    simp only [map_neg,neg_neg,inner_zero_left,add_zero] at j
    exact j
  have dr (r) : HasDerivAt (fun x => f x-f (D-x)) (g r+g (D-r)) r := by
    have a := (df r).sub ((df (D-r)).comp r ((hasDerivAt_id' r).const_sub D))
    simp [Function.comp_def] at a
    exact a
  obtain ⟨x,m,e⟩ := exists_hasDerivAt_eq_slope _ _ hd
    (fun r _ => (dr r).continuousAt.continuousWithinAt) (fun r _ => dr r)
  have f0 : f 0 = 0 := by simp [f]
  rw [sub_self,sub_zero,f0,sub_zero] at e
  have bound (r) (a : r ∈ Ioo 0 D) : g r ≤ c-w*r/2 := by
    have h := real_inner_le_norm b (fderiv ℝ u (p-r • t) t)
    have j := (fderiv ℝ u (p-r • t)).le_opNorm t
    rw [show ‖b‖ = 1 from rayUnit v,one_mul] at h
    rw [show ‖t‖ = 1 from rayUnit n,mul_one] at j
    exact (h.trans (j.trans (jacOp _))).trans (by have z := gap r a;unfold gap8 at z; linarith)
  have a := mul_le_mul_of_nonneg_right (add_le_add (bound x m)
    (bound (D-x) ⟨sub_pos.mpr m.2,sub_lt_self _ m.1⟩)) hd.le
  have h : f D ≤ c*D-w*D^2/4 := by linarith [(eq_div_iff hd.ne').mp e]
  have eq : dist (p-D • t) q = dist p q-D := by
    rw [dist_eq_norm,sub_right_comm,← rayScale p q,← sub_smul,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr le),rayUnit n,mul_one]
  have val : ⟪b,u p-u q⟫ = dist (u p) (u q) := by
    rw [← rayScale,real_inner_smul_right]
    change _ * ⟪b,b⟫ = _
    rw [real_inner_self_eq_norm_sq,show ‖b‖ = 1 from rayUnit v,one_pow,mul_one]
  change c*dist (p-D • t) q - ⟪b,u (p-D • t)-u q⟫ ≤ _
  unfold slack
  unfold f at h
  rw [eq,inner_sub_right]
  rw [inner_sub_right] at h val
  linarith
#print axioms radialDrop8
