import KCurve
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

def outwardCone (u : Plane → Plane) (K : Set Plane) (c M m r : ℝ) : Set Plane :=
  {x | ∃ s ∈ K, ∃ q ∈ K, ‖s‖ ≤ M ∧ ‖q‖ ≤ M ∧
    m ≤ dist s q ∧ slack u c s q = 0 ∧
    fderiv ℝ u s (rayDir s q) = c • rayDir (u s) (u q) ∧
    m ≤ ⟪rayDir (u s) (u q),bend u s (rayDir s q)⟫ ∧
    x ≠ s ∧ dist x s < r ∧ (dist (rayDir x s) (rayDir s q) < r ∨ dist (rayDir x s) (-(rayDir s q)) < r)}

theorem curvContinuous {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) (c : ℝ) :
    Continuous (fun z : Plane × Plane × Plane => outCurv u c z.1 z.2.1 z.2.2) := by
  have a := hs.continuous
  have b := hs.continuous_fderiv (by simp)
  have d := (contDiff_infty_iff_fderiv.mp hs).2.continuous_fderiv (by simp)
  unfold outCurv bend
  fun_prop

theorem curvAtEnd {u : Plane → Plane} {s q : Plane} {m c : ℝ} (hc : 0 < c)
    (hm : 0 < m) (l : m ≤ dist s q) (tight : slack u c s q = 0)
    (sat : fderiv ℝ u s (rayDir s q) = c • rayDir (u s) (u q))
    (b : m ≤ ⟪rayDir (u s) (u q),bend u s (rayDir s q)⟫) :
    c*m*m ≤ outCurv u c s q (rayDir s q) := by
  have z := sub_eq_zero.mp tight
  have n := dist_pos.mp (hm.trans_le l)
  have ne := dist_pos.mp ((mul_pos hc (hm.trans_le l)).trans_eq z)
  have g := mul_le_mul (mul_le_mul_of_nonneg_left l hc.le) b hm.le
    (mul_nonneg hc.le dist_nonneg)
  rw [z,← real_inner_smul_left,rayScale] at g
  unfold outCurv
  rw [sat,norm_smul,rayUnit n,rayUnit ne,Real.norm_eq_abs,abs_of_pos hc]
  linarith

theorem nearC {u : Plane → Plane} {K : Set Plane} {c : ℝ} (hs : ContDiff ℝ ∞ u)
    (hc : 0 < c) (hk : allowed u c K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (M : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ r > (0:ℝ), Disjoint K (outwardCone u K c M m r) := by
  let T := closedBall (0:Plane) (M+1) ×ˢ closedBall (0:Plane) M ×ˢ sphere (0:Plane) 1
  have k : IsCompact T := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  have g := k.uniformContinuousOn_of_continuous (curvContinuous hs c).continuousOn
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp g (c*m*m) (by positivity)
  refine ⟨min δ 1,lt_min hd one_pos,disjoint_left.mpr ?_⟩
  rintro x mx ⟨s,ms,q,mq,bs,bq,l,tight,sat,b,n,d,ang⟩
  let w := rayDir x s
  let y := fun a : ℝ => s + a • w
  have hw : ‖w‖ = 1 := rayUnit n
  have ht := rayUnit (dist_pos.mp (hm.trans_le l))
  have nq : q ∈ closedBall (0:Plane) M := mem_closedBall_zero_iff.mpr bq
  have pos (a : ℝ) (ma : a ∈ Ioo 0 (dist x s)) : 0 < outCurv u c (y a) q w := by
    have ad := ma.2.trans d
    have e : dist (y a) s = a := by
      rw [dist_eq_norm,show y a-s = a • w by unfold y;abel,norm_smul,hw,mul_one,
        Real.norm_eq_abs,abs_of_pos ma.1]
    have z : (y a,q,w) ∈ T :=
      ⟨mem_closedBall.mpr (by linarith [dist_triangle (y a) s 0,dist_zero_right s,(lt_min_iff.mp ad).2]),
        nq,mem_sphere_zero_iff_norm.mpr hw⟩
    have aux (t : Plane) (unit : ‖t‖ = 1) (close : dist w t < min δ 1)
        (bound : c*m*m ≤ outCurv u c s q t) : 0 < outCurv u c (y a) q w := by
      have z' : (s,q,t) ∈ T := ⟨mem_closedBall_zero_iff.mpr (by linarith),nq,
        mem_sphere_zero_iff_norm.mpr unit⟩
      have v := h _ z _ z' (by
        simp only [Prod.dist_eq,e,dist_self,max_lt_iff]
        exact ⟨(lt_min_iff.mp ad).1,hd,(lt_min_iff.mp close).1⟩)
      rw [Real.dist_eq] at v
      linarith [(abs_lt.mp v).1]
    have lower := curvAtEnd hc hm l tight sat b
    rcases ang with l|l
    · exact aux _ ht l lower
    · exact aux _ (by rw [norm_neg,ht]) l (by simpa [outCurv,bend] using lower)
  have a := strictlyAbove (dist_pos.mpr n) (fun r => -deficit u c (y r) q)
    (fun r => outSlope u c (y r) q w) (fun r => outCurv u c (y r) q w)
    (by simp [y,deficit,← sub_eq_zero.mp tight,mul_pow])
    (by simpa [y] using outInitial hc (reg s ms) (dist_pos.mp (hm.trans_le l)) tight sat w)
    (fun r => (outDeriv hs c s q w r).1) (fun r => (outDeriv hs c s q w r).2) pos
  have f := hk.2.2.dist_le_mul x mx q mq
  rw [Real.coe_toNNReal _ hc.le] at f
  have z : y (dist x s) = x := by unfold y w;rw [rayScale];abel
  rw [z,deficit,← mul_pow] at a
  exact (not_lt.mpr (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg f 2))) (neg_pos.mp a)
#print axioms curvContinuous
#print axioms curvAtEnd
#print axioms nearC

