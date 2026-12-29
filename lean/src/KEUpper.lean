import KLevel
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

theorem projectedTaylor {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {d H : ℝ} (hd : 0 < d) (s w b : Plane)
    (h : ∀ r ∈ Ioo (0:ℝ) d, -H ≤ ⟪b,bend u (s+r • w) w⟫) :
    d*⟪b,fderiv ℝ u s w⟫ - H*d^2/2 ≤ ⟪b,u (s+d • w)-u s⟫ := by
  let x := fun r : ℝ => s+r • w
  let a := ⟪b,fderiv ℝ u s w⟫
  let f := fun r : ℝ => ⟪b,u (x r)-u s⟫ - r*a
  let g := fun r : ℝ => ⟪b,fderiv ℝ u (x r) w⟫ - a
  obtain ⟨du,k⟩ := contDiff_infty_iff_fderiv.mp hs
  have dx (r) : HasDerivAt x w r := by simpa only [one_smul] using ((hasDerivAt_id' r).smul_const w).const_add s
  have df (r) : HasDerivAt f (g r) r := by
    have v := ((du _).hasFDerivAt.comp_hasDerivAt r (dx r)).sub_const (u s)
    have e := ((hasDerivAt_const r b).inner ℝ v).sub ((hasDerivAt_id' r).mul_const a)
    simp only [one_mul,inner_zero_left,add_zero] at e
    exact e
  have dg (r) : HasDerivAt g ⟪b,bend u (x r) w⟫ r := by
    have v := (((k.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (dx r)).clm_apply
      (hasDerivAt_const r w))
    have e := ((hasDerivAt_const r b).inner ℝ v).sub_const a
    simp only [inner_zero_left,add_zero,map_zero] at e
    exact e
  have l (r) (m : r ∈ Ioo (0:ℝ) d) : -H*r ≤ g r := by
    obtain ⟨z,n,v⟩ := exists_hasDerivAt_eq_slope g (fun r => ⟪b,bend u (x r) w⟫) m.1
      (fun y _ => (dg y).continuousAt.continuousWithinAt) (fun y _ => dg y)
    rw [show g 0 = 0 by simp [g,a,x],sub_zero,sub_zero,eq_div_iff m.1.ne'] at v
    rw [← v]
    exact mul_le_mul_of_nonneg_right (h z ⟨n.1,n.2.trans m.2⟩) m.1.le
  have v := firstGrowth hd f g df l
  rw [show f 0 = 0 by simp [f,x],zero_add] at v
  change _ ≤ ⟪b,u (s+d • w)-u s⟫ - d*⟪b,fderiv ℝ u s w⟫ at v
  linarith

theorem axialDistance {s q w : Plane} {d : ℝ} (hd : 0 < d) (n : s ≠ q) :
    let t := rayDir s q
    dist (s+d • w) q ≤ dist s q + d*⟪t,w⟫ +
      d^2*dist w t^2/(2*(dist s q+d)) := by
  intro t
  let L := dist s q
  let x := s+d • w
  let y := s+d • t
  have p : 0 < L := dist_pos.mpr n
  have e : y-q = (L+d) • t := by unfold y t L;rw [add_smul,rayScale];abel
  have b : dist y q = L+d := by
    rw [dist_eq_norm,e,norm_smul,show ‖t‖ = 1 from rayUnit n,Real.norm_eq_abs,
      abs_of_pos (by positivity),mul_one]
  have h : rayDir y q = t := by
    rw [rayDir,e,b,inv_smul_smul₀ (by positivity : L+d ≠ 0)]
  have a := distQuadratic y q x (dist_pos.mp (b.symm ▸ add_pos p hd))
  rw [h,b,show x-y = d • (w-t) by unfold x y;rw [smul_sub];abel,
    real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,show ‖t‖ = 1 from rayUnit n,
    show dist x y = d*dist w t by unfold x y;rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos hd],
    mul_pow] at a
  change dist x q ≤ L + _ + _/(2*(L+d))
  linarith
#print axioms projectedTaylor
#print axioms axialDistance
