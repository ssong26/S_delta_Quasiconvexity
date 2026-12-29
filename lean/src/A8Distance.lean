import A8Compact
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def closest8 (f : Plane → ℝ) (c : ℝ) (p : Plane) : Plane := by
  classical
  exact if h : {z | f z = c}.Nonempty then
    ((isClosed_closure (s := {z | f z = c})).exists_infDist_eq_dist
      (closure_nonempty_iff.mpr h) p).choose else p

theorem distance8 {f : Plane → ℝ} (hf : Continuous f) {c m r : ℝ} (hm : 0 < m)
    (reg : ∀ z, |f z-c| < r → DifferentiableAt ℝ f z ∧ m ≤ ‖fderiv ℝ f z‖)
    {p : Plane} (hp : f p ≤ c) (h : c-f p < r) :
    f (closest8 f c p) = c ∧ dist p (closest8 f c p) ≤ 2*(c-f p)/m ∧
    ∀ z, f z = c → dist p (closest8 f c p) ≤ dist p z := by
  let D := 2*(c-f p)/m
  have d : 0 ≤ D := div_nonneg (by linarith) hm.le
  have a := mem_closedBall_self (x := p) d
  have hit : ∃ z ∈ closedBall p D, c ≤ f z := by
    by_contra! no
    let F := fun z => c-f z + (3*m/4)*dist z p
    obtain ⟨z,hz,w⟩ := (isCompact_closedBall p D).exists_isMinOn ⟨p,a⟩
      (show Continuous F by unfold F;fun_prop).continuousOn
    have b : F z ≤ F p := w a
    simp only [F,dist_self,mul_zero,add_zero] at b
    have l := no z hz
    have i : dist z p < D := by
      rw [show D = _ from rfl,lt_div_iff₀ hm]
      nlinarith [mul_nonneg hm.le (dist_nonneg (x := z) (y := p))]
    obtain ⟨df,g⟩ := reg z (by rw [abs_of_neg (sub_neg.mpr l)];nlinarith [mul_nonneg hm.le (dist_nonneg (x := z) (y := p))])
    let v := grad f z
    have n : m ≤ ‖v‖ := by simpa [v,grad] using g
    have e : fderiv ℝ f z v = ‖v‖^2 := by
      rw [← real_inner_self_eq_norm_sq,show ⟪v,v⟫ = _ from ev f z v];rfl
    have t := (df.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    rw [e] at t
    have j : 3*m/4*‖v‖ < ‖v‖^2 := by nlinarith
    have u : Tendsto (fun s : ℝ => z+s • v) (𝓝[>] 0) (𝓝 z) := by
      simpa using (show Continuous (fun s : ℝ => z+s • v) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    obtain ⟨s,y,k,o⟩ := ((t.eventually (lt_mem_nhds j)).and
      ((u.eventually (closedBall_mem_nhds_of_mem (show z ∈ ball p D from i))).and
        self_mem_nhdsWithin)).exists
    have ps : 0 < s := o
    simp only [zero_add,zero_smul,add_zero,smul_eq_mul,inv_mul_eq_div] at y
    have yy := (lt_div_iff₀ ps).mp y
    have q : F z ≤ F (z+s • v) := w k
    have tr := dist_triangle (z+s • v) z p
    rw [dist_eq_norm (z+s • v) z,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ps] at tr
    unfold F at q
    nlinarith [mul_le_mul_of_nonneg_left tr hm.le]
  obtain ⟨x,hx,y⟩ := hit
  obtain ⟨z,hz,w⟩ := (convex_closedBall p D).isPreconnected.intermediate_value a hx hf.continuousOn
    (show c ∈ Icc (f p) (f x) from ⟨hp,y⟩)
  have hn : {z | f z = c}.Nonempty := ⟨z,w⟩
  unfold closest8
  rw [dite_eq_left hn]
  have spec := (isClosed_closure.exists_infDist_eq_dist (closure_nonempty_iff.mpr hn) p).choose_spec
  have eq : closure {z | f z = c} = {z | f z = c} := (isClosed_eq hf continuous_const).closure_eq
  refine ⟨show _ ∈ {z | f z = c} from (Set.ext_iff.mp eq _).mp spec.1,?_,?_⟩
  · rw [← spec.2,eq]
    exact (infDist_le_dist_of_mem (show z ∈ {z | f z = c} from w)).trans
      (by rw [dist_comm];exact hz)
  · intro y hy
    rw [← spec.2,eq]
    exact infDist_le_dist_of_mem hy
#print axioms distance8
