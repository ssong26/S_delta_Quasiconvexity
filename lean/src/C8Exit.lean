import C8Slope
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem supportExit8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} {p q e : Plane} {c ε G R r : ℝ} (hk : allowed u c K) (hc : 0 < c)
    (mq : q ∈ K) (v : u p ≠ u q) (bad : slack u c p q < ε*dist p q)
    (he : ‖e‖ = 1) (g : 0 < G) (l : dist p q ≤ R) (pos : 0 < ε) (pr : 0 < R)
    (le : 4*ε*R/G ≤ r) (d : ∀ x : Plane, dist x p ≤ r →
      x ≠ q ∧ G/4 ≤ fderiv ℝ (supportH u c p q) x e) : p-r • e ∉ K := by
  intro m
  let F := supportH u c p q
  let z := fun x : ℝ => p-x • e
  have t := lt_of_lt_of_le (by positivity : 0 < 4*ε*R/G) le
  have w (x : ℝ) (a : x ∈ Icc 0 r) : z x ≠ q ∧ G/4 ≤ fderiv ℝ F (z x) e := by
    apply d
    unfold z
    rw [dist_self_sub_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg a.1];exact a.2
  have j (x : ℝ) (a : x ∈ Icc 0 r) :
      HasDerivAt (F ∘ z) (-(fderiv ℝ F (z x) e)) x := by
    have l : HasDerivAt z (-e) x := by
      simpa only [one_smul] using ((hasDerivAt_id' x).smul_const e).const_sub p
    have b : DifferentiableAt ℝ (fun y => dist y q) (z x) :=
      differentiableAt_id.dist ℝ (differentiableAt_const q) (w _ a).1
    have k : DifferentiableAt ℝ F (z x) := (b.const_mul c).sub
      ((innerSL ℝ (rayDir (u p) (u q))).differentiableAt.comp _
        ((hs.differentiable (by simp) _).sub_const (u q)))
    simpa using k.hasFDerivAt.comp_hasDerivAt x l
  obtain ⟨x,h,i⟩ := exists_hasDerivAt_eq_slope _ _ t
    (fun x a => (j x a).continuousAt.continuousWithinAt) (fun x a => j x (Ioo_subset_Icc_self a))
  have y : F (z 0) = slack u c p q := by
    rw [show z 0 = p by simp [z]]
    unfold F supportH slack
    rw [← rayScale (u p) (u q),real_inner_smul_right,real_inner_self_eq_norm_sq,rayUnit v]
    ring
  have b : 0 ≤ F (z r) := (show 0 ≤ slack u c (z r) q from sub_nonneg.mpr (by
    simpa only [Real.coe_toNNReal _ hc.le] using hk.2.2.dist_le_mul (z r) m q mq)).trans
      (supportUpper _ _ _ _ _)
  simp only [Function.comp_apply,y,sub_zero] at i
  linarith only [b,bad,(eq_div_iff t.ne').mp i,(div_le_iff₀ g).mp le,
    mul_le_mul_of_nonneg_left l pos.le,mul_le_mul_of_nonneg_right (w x (Ioo_subset_Icc_self h)).2 t.le]
#print axioms supportExit8
