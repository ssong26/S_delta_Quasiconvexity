import B4Stage
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem chord8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {p q : Plane} (n : p ≠ q) (ne : u p ≠ u q) :
    let t := rayDir p q
    let b := rayDir (u p) (u q)
    let L := dist p q
    let g := fun r : ℝ => ⟪b,fderiv ℝ u (p-r • t) t⟫
    ∃ x ∈ Ioo 0 L, (g x+g (L-x))*L = 2*dist (u p) (u q) := by
  intro t b L g
  let f := fun r : ℝ => ⟪b,u p-u (p-r • t)⟫
  have df (r) : HasDerivAt f (g r) r := by
    have v : HasDerivAt (fun y : ℝ => p-y • t) (-t) r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const t).const_sub p
    have j := (hasDerivAt_const r b).inner ℝ
      ((((hs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r v).const_sub (u p))
    simp only [map_neg,neg_neg,inner_zero_left,add_zero] at j
    exact j
  have d (r) : HasDerivAt (fun x => f x-f (L-x)) (g r+g (L-r)) r := by
    have a := (df r).sub ((df (L-r)).comp r ((hasDerivAt_id' r).const_sub L))
    simp [Function.comp_def] at a
    exact a
  have l : 0 < L := dist_pos.mpr n
  obtain ⟨x,m,e⟩ := exists_hasDerivAt_eq_slope _ _ l
    (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => d r)
  have f0 : f 0 = 0 := by simp [f]
  have fL : f L = dist (u p) (u q) := by
    unfold f
    rw [show p-L • t = q by unfold L t;rw [rayScale];abel,← rayScale (u p) (u q)]
    change ⟪b,dist (u p) (u q) • b⟫ = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,show ‖b‖ = 1 from rayUnit ne,one_pow,mul_one]
  rw [sub_self,sub_zero,f0,fL,sub_zero] at e
  exact ⟨x,m,by linarith [(eq_div_iff l.ne').mp e]⟩
#print axioms chord8

