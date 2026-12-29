import KLength
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey

theorem firstGrowth {d a : ℝ} (hd : 0 < d) (f g : ℝ → ℝ)
    (df : ∀ x, HasDerivAt f (g x) x)
    (lower : ∀ x ∈ Ioo 0 d, a*x ≤ g x) :
    f 0 + a*d^2/2 ≤ f d := by
  let F := fun x => f x - a*(x*x)/2
  have h (x) : HasDerivAt F (g x - a*x) x := by
    have j := hasDerivAt_id' x
    convert (df x).sub ((((j.mul j).const_mul a).div_const 2)) using 1
    ring
  obtain ⟨x,m,l⟩ := exists_hasDerivAt_eq_slope F (fun x => g x - a*x) hd
    (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => h y)
  rw [sub_zero,eq_div_iff hd.ne'] at l
  unfold F at l
  linarith [mul_le_mul_of_nonneg_right (lower x m) hd.le]

theorem inwardGrowth {u : Plane → Plane} (hs : ContDiff ℝ 1 u)
    {s q t : Plane} {d c a : ℝ} (hd : 0 < d) (ht : ‖t‖ = 1)
    (ray : s-q = dist s q • t) (neq : u (s+d • t) ≠ u q)
    (depth : ∀ r ∈ Ioo 0 d, a*r ≤ c-X (jacobian u (s+r • t))) :
    supportH u c (s+d • t) q s + a*d^2/2 ≤ slack u c (s+d • t) q := by
  let p := s+d • t
  let b := rayDir (u p) (u q)
  let x := fun r : ℝ => s+r • t
  let f := fun r : ℝ => c*(dist s q+r) - ⟪b,u (x r)-u q⟫
  let g := fun r : ℝ => c - ⟪b,fderiv ℝ u (x r) t⟫
  have df (r) : HasDerivAt f (g r) r := by
    have dx : HasDerivAt x t r := by simpa only [one_smul] using ((hasDerivAt_id' r).smul_const t).const_add s
    have h := (((hs.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt r dx).sub_const (u q)
    have l := (((hasDerivAt_id' r).const_add (dist s q)).const_mul c).sub
      ((hasDerivAt_const r b).inner ℝ h)
    simp only [mul_one,inner_zero_left,add_zero] at l
    exact l
  have hb : ‖b‖ = 1 := rayUnit neq
  have low (r) (m : r ∈ Ioo 0 d) : a*r ≤ g r := by
    apply (depth r m).trans
    apply sub_le_sub_left
    have h := real_inner_le_norm b (fderiv ℝ u (x r) t)
    rw [hb,one_mul] at h
    have k := (fderiv ℝ u (x r)).le_opNorm t
    rw [ht,mul_one] at k
    exact h.trans (k.trans (jacOp _))
  have k := firstGrowth hd f g df low
  have l : dist p q = dist s q+d := by
    unfold p
    rw [dist_eq_norm,add_sub_right_comm,ray,← add_smul,norm_smul,ht,mul_one,
      Real.norm_eq_abs,abs_of_pos (add_pos_of_nonneg_of_pos dist_nonneg hd)]
  have e : ⟪b,u p-u q⟫ = dist (u p) (u q) := by
    have h : dist (u p) (u q) • b = u p-u q := rayScale _ _
    conv_lhs => rhs;rw [← h]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hb,one_pow,mul_one]
  have h0 : f 0 = supportH u c p q s := by simp [f,supportH,x,b]
  have h1 : f d = slack u c p q := by
    change c*(dist s q+d) - ⟪b,u p-u q⟫ = c*dist p q-dist (u p) (u q)
    rw [e,l]
  rw [h0,h1] at k
  exact k
#print axioms firstGrowth
#print axioms inwardGrowth

