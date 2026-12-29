import KLusin
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem chordWitness {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {s q : Plane} {c : ℝ} (hc : 0 < c) (n : s ≠ q) (tight : slack u c s q = 0)
    (rs : X (jacobian u s) ≤ c) (rq : X (jacobian u q) ≤ c) :
    let t := rayDir s q
    let b := rayDir (u s) (u q)
    ∃ x ∈ Ioo 0 (dist s q), ∃ y ∈ Ioo 0 (dist s q), ∃ z ∈ Ioo 0 (dist s q),
      ⟪b,fderiv ℝ u (s-x • t) t⟫ = c ∧
      ⟪b,bend u (s-y • t) t⟫ ≤ 0 ∧ 0 ≤ ⟪b,bend u (s-z • t) t⟫ := by
  intro t b
  let L := dist s q
  have pos : 0 < L := dist_pos.mpr n
  have h := sub_eq_zero.mp tight
  have ne := dist_pos.mp ((mul_pos hc pos).trans_eq h)
  have ht : ‖t‖ = 1 := rayUnit n
  have hb : ‖b‖ = 1 := rayUnit ne
  let p := fun r : ℝ => s-r • t
  let f := fun r => ⟪b,u s-u (p r)⟫
  let g := fun r => ⟪b,fderiv ℝ u (p r) t⟫
  let a := fun r => -⟪b,bend u (p r) t⟫
  have dp (r) : HasDerivAt p (-t) r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const t).const_sub s
  obtain ⟨du,k⟩ := contDiff_infty_iff_fderiv.mp hs
  have df (r) : HasDerivAt f (g r) r := by
    have j := (hasDerivAt_const r b).inner ℝ (((du _).hasFDerivAt.comp_hasDerivAt r (dp r)).const_sub (u s))
    simp only [map_neg,neg_neg,inner_zero_left,add_zero] at j
    exact j
  have dg (r) : HasDerivAt g (a r) r := by
    have v := (((k.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (dp r)).clm_apply
      (hasDerivAt_const r t))
    have j := (hasDerivAt_const r b).inner ℝ v
    simp only [map_neg,neg_apply,inner_neg_right,inner_zero_left,map_zero,add_zero] at j
    exact j
  have p0 : p 0 = s := by simp [p]
  have pL : p L = q := by unfold p L t;rw [rayScale];abel
  have f0 : f 0 = 0 := by simp [f,p0]
  have fL : f L = c*L := by
    unfold f
    rw [pL,← rayScale (u s) (u q)]
    change ⟪b,dist (u s) (u q) • b⟫ = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hb,one_pow,mul_one,h]
  have top (r : ℝ) (j : X (jacobian u (p r)) ≤ c) : g r ≤ c := by
    have l := real_inner_le_norm b (fderiv ℝ u (p r) t)
    have e := (fderiv ℝ u (p r)).le_opNorm t
    rw [ht,mul_one] at e
    rw [hb,one_mul] at l
    exact l.trans (e.trans ((jacOp _).trans j))
  obtain ⟨x,m,e⟩ := exists_hasDerivAt_eq_slope f g pos
    (fun r _ => (df r).continuousAt.continuousWithinAt) (fun r _ => df r)
  rw [f0,fL,sub_zero,sub_zero,mul_div_cancel_right₀ _ pos.ne'] at e
  have cc := (show Continuous g from continuous_iff_continuousAt.mpr fun r => (dg r).continuousAt)
  obtain ⟨y,j,l⟩ := exists_hasDerivAt_eq_slope g a m.1 cc.continuousOn (fun r _ => dg r)
  obtain ⟨z,o,v⟩ := exists_hasDerivAt_eq_slope g a m.2 cc.continuousOn (fun r _ => dg r)
  refine ⟨x,m,y,⟨j.1,j.2.trans m.2⟩,z,⟨m.1.trans o.1,o.2⟩,e,?_,?_⟩
  · have d : 0 ≤ a y := l.symm ▸ div_nonneg (sub_nonneg.mpr ((top 0 (p0.symm ▸ rs)).trans_eq e.symm)) (sub_nonneg.mpr m.1.le)
    exact neg_nonneg.mp d
  · have d : a z ≤ 0 := v.symm ▸ div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((top L (pL.symm ▸ rq)).trans_eq e.symm)) (sub_nonneg.mpr m.2.le)
    exact neg_nonpos.mp d
#print axioms chordWitness
