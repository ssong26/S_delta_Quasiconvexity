import MTau
import KRegion
import KBend
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ}

theorem Curve.tauUnif (h : Curve u K S c) {η : ℝ} (he : 0 < η) :
    ∃ δ > (0:ℝ), ∀ s ∈ S, ∀ x ∈ S, dist x s < δ → dist (tauOut u x) (tauOut u s) < η := by
  have := h.k.uniformContinuousOn_of_continuous h.tauCont
  obtain ⟨δ,hd,b⟩ := Metric.uniformContinuousOn_iff.mp this η he
  exact ⟨δ,hd,fun s m x l d => b x l s m d⟩

theorem Curve.normBound (h : Curve u K S c) : ∃ M > (0:ℝ), ∀ s ∈ S, ‖fderiv ℝ F[u] s‖ ≤ M := by
  obtain ⟨M,b⟩ := h.k.exists_bound_of_continuousOn (f := fderiv ℝ F[u])
    (fun s m => ((h.sm s m).continuousAt_fderiv (by simp)).continuousWithinAt)
  exact ⟨max M 1,by positivity,fun s m => (b s m).trans (le_max_left _ _)⟩

theorem Curve.foot (h : Curve u K S c) : ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ s ∈ S, ∀ p e : Plane,
    dist p s < δ → ‖e‖ = 1 → dist e (tauOut u s) < δ → 0 ≤ c-X (jacobian u p) →
    c-X (jacobian u p) ≤ C*dist p s ∧
    ∃ r, 0 ≤ r ∧ r ≤ C*(c-X (jacobian u p)) ∧ c-X (jacobian u p) ≤ C*r ∧
      X (jacobian u (p-r • e)) = c := by
  obtain ⟨m,hm,sl⟩ := h.slope
  obtain ⟨M,hM,nb⟩ := h.normBound
  obtain ⟨d,hd,lin⟩ := nearLinear (f := F[u]) h.k h.sm (show 0 < m/4 by positivity)
  let δ := min (d/2) (min (m/(4*M)) (d*m/(8*(M+m))))
  refine ⟨δ,by positivity,2/m+M+m,by positivity,?_⟩
  intro s ms p e dp ue de gp
  have a1 := dp.trans_le (min_le_left _ _)
  have a2 := de.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a3 := dp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set G := c-X (jacobian u p)
  have lv := h.lev s ms
  have grow : G ≤ (M+m)*dist p s := by
    have a := abs_le.mp (lin s ms p s (by linarith) (by rwa [dist_self]))
    have b := (fderiv ℝ F[u] s).le_opNorm (p-s)
    rw [← dist_eq_norm,Real.norm_eq_abs] at b
    have b' := (abs_le.mp (b.trans (mul_le_mul_of_nonneg_right (nb s ms) dist_nonneg))).1
    simp only [lv] at a
    nlinarith [a.1,dist_nonneg (x := p) (y := s)]
  have se : 3*m/4 ≤ -fderiv ℝ F[u] s e := by
    have b := (fderiv ℝ F[u] s).le_opNorm (e-tauOut u s)
    rw [← dist_eq_norm,Real.norm_eq_abs,map_sub] at b
    have b' := (abs_le.mp (b.trans (mul_le_mul_of_nonneg_right (nb s ms) dist_nonneg))).2
    rw [lt_div_iff₀ (by positivity)] at a2
    linarith [sl s ms]
  have pt (r : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ d/2) :
      |X (jacobian u (p-r • e))-X (jacobian u p)+r*fderiv ℝ F[u] s e| ≤ m/4*r := by
    have nn : dist (p-r • e) p = r := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,ue,mul_one,Real.norm_eq_abs,abs_of_nonneg r0]
    have a := lin s ms (p-r • e) p (by
      have := dist_triangle (p-r • e) p s
      linarith) (by linarith)
    rw [nn,show p-r • e-p = -(r • e) by abel,map_neg,map_smul,smul_eq_mul,sub_neg_eq_add] at a
    exact a
  have R1 : 2*G/m ≤ d/2 := by
    rw [lt_div_iff₀ (by positivity)] at a3
    rw [div_le_div_iff₀ hm two_pos]
    nlinarith
  have R0 : 0 ≤ 2*G/m := by positivity
  have top : c ≤ X (jacobian u (p-(2*G/m) • e)) := by
    have a := (abs_le.mp (pt _ R0 R1)).1
    have b := mul_le_mul_of_nonneg_left se R0
    have e1 : 2*G/m*m = 2*G := by field_simp
    nlinarith
  have con : ContinuousOn (fun r : ℝ => X (jacobian u (p-r • e))) (Icc 0 (2*G/m)) :=
    (h.cf.comp (by fun_prop : Continuous fun r : ℝ => p-r • e)).continuousOn
  obtain ⟨r,⟨r0,r1⟩,eq⟩ := intermediate_value_Icc R0 con
    (show c ∈ _ from ⟨by simp only [zero_smul,sub_zero];linarith,top⟩)
  refine ⟨grow.trans (mul_le_mul_of_nonneg_right (by have : 0 < 2/m := by positivity
                                                     linarith) dist_nonneg),r,r0,?_,?_,eq⟩
  · refine r1.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) gp
  · have a := (abs_le.mp (pt r r0 (r1.trans R1))).2
    have b := (fderiv ℝ F[u] s).le_opNorm e
    rw [ue,mul_one,Real.norm_eq_abs] at b
    have b' := mul_le_mul_of_nonneg_left (abs_le.mp (b.trans (nb s ms))).1 r0
    simp only at eq
    rw [eq] at a
    have : 0 ≤ 2/m*r := by positivity
    nlinarith

set_option maxHeartbeats 800000 in
theorem Curve.outNone (h : Curve u K S c) {P S₂ : Set Plane} (PS : P ⊆ S) (S2 : S₂ ⊆ S)
    (two : TwoSided F[u] c P S₂) {a R : ℝ} (ha : 0 < a)
    (partner : ∀ y ∈ S₂, y ∈ K ∧ ∃ q ∈ K, ‖q‖ ≤ R ∧ a ≤ dist y q ∧ slack u c y q = 0 ∧
      0 ≤ levelDir u y q ∧ tilt u c y q ≤ 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b > (0:ℝ), ∀ p ∈ K, ∀ s ∈ P, dist p s < b → κ*dist p s ≤ c-X (jacobian u p) →
      c-X (jacobian u p) ≤ 0 := by
  obtain ⟨m,hm,sl⟩ := h.slope
  obtain ⟨d,hd,C,hC,ft⟩ := h.foot
  obtain ⟨R',bR⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp h.k.isBounded
  obtain ⟨η,hη,far⟩ := nearCDepth h.hs h.cp h.hk h.reg (max R R') (m := min m a) (lt_min hm ha)
  obtain ⟨d1,hd1,ut⟩ := h.tauUnif (show 0 < η/2 by positivity)
  let D := 1+C*C
  have hD : 0 < D := by positivity
  let ν := η*κ/(4*C*D)
  have hν : 0 < ν := by positivity
  obtain ⟨d2,hd2,tw⟩ := two ν hν
  let Q := D*(1+ν)
  have hQ : 0 < Q := by positivity
  refine ⟨min d (min (d1/Q) (min (d2/D) (η/(C*C)))),by positivity,?_⟩
  intro p mp s ms dp lo
  by_contra! gp
  have a1 := dp.trans_le (min_le_left _ _)
  have a2 := dp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a3 := dp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a4 := dp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [lt_div_iff₀ (by positivity)] at a2 a3 a4
  obtain ⟨up,r,r0,r1,r2,eq⟩ := ft s (PS ms) p (tauOut u s) a1 (h.tauSpec (PS ms)).1 (by rwa [dist_self]) gp.le
  set G := c-X (jacobian u p)
  set τ := tauOut u s
  have uτ : ‖τ‖ = 1 := (h.tauSpec (PS ms)).1
  have dpos : 0 < dist p s := by
    by_contra! w
    have := up.trans (mul_nonpos_of_nonneg_of_nonpos hC.le w)
    linarith
  have rpos : 0 < r := by
    by_contra! w
    have := r2.trans (mul_nonpos_of_nonneg_of_nonpos hC.le w)
    linarith
  let x := p-r • τ
  have rC : r ≤ C*C*dist p s := by
    refine r1.trans ?_
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left up hC.le
  have dx : dist x s ≤ D*dist p s := by
    have t := dist_triangle x p s
    have : dist x p = r := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,uτ,mul_one,Real.norm_eq_abs,abs_of_nonneg r0]
    unfold D;linarith
  obtain ⟨y,my,_,_,dy,_⟩ := tw s ms x eq (D*dist p s) ⟨by positivity,by linarith⟩ dx
  obtain ⟨yK,q,mq,nq,aq,sq,lq,tq⟩ := partner y my
  have ne : y ≠ q := dist_pos.mp (ha.trans_le aq)
  obtain ⟨dir,sat⟩ := h.outDir (S2 my) ne sq lq tq
  have ne' : u y ≠ u q := dist_pos.mp ((mul_pos h.cp (dist_pos.mpr ne)).trans_eq (sub_eq_zero.mp sq))
  have bd := levelBend h.hs (h.gap' y (S2 my)) (rayUnit ne) (rayUnit ne') (by rw [sat];congr 1;exact (h.lev y (S2 my)).symm)
  have b1 : min m a ≤ ⟪rayDir (u y) (u q),bend u y (rayDir y q)⟫ := by
    rw [← bd,dir,map_neg]
    exact (min_le_left _ _).trans (sl y (S2 my))
  have ny : ‖y‖ ≤ R' := mem_closedBall_zero_iff.mp (bR (S2 my))
  have key := far y yK q mq (ny.trans (le_max_right _ _)) (nq.trans (le_max_left _ _))
    ((min_le_right _ _).trans aq) sq sat b1 r ⟨rpos,by nlinarith⟩ (tauOut u y)
    (Or.inr (by rw [dir,neg_neg])) p mp
  have ys : dist y s < d1 := by
    have t := dist_triangle y x s
    unfold Q at a2;nlinarith
  have t1 := ut s (PS ms) y (S2 my) ys
  have t2 : dist p (y+r • tauOut u y) ≤ dist y x + r*dist (tauOut u y) τ := by
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
    have e : p-(y+r • tauOut u y) = -(y-x)-r • (tauOut u y-τ) := by unfold x;rw [smul_sub];abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg r0]
  have t3 : ν*(D*dist p s) ≤ η/4*r := by
    have : κ*dist p s ≤ C*r := lo.trans r2
    have e : ν*(D*dist p s) = η/(4*C)*(κ*dist p s) := by unfold ν;field_simp
    rw [e]
    calc _ ≤ η/(4*C)*(C*r) := by gcongr
      _ = _ := by field_simp
  have t4 : r*dist (tauOut u y) τ ≤ r*(η/2) := mul_le_mul_of_nonneg_left t1.le r0
  nlinarith [mul_pos hη rpos]
#print axioms Curve.foot
#print axioms Curve.outNone
