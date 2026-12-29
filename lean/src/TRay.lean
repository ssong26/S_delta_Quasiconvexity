import TFare
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Morrey
def alongSlack (u : Plane → Plane) (c : ℝ) (p q e : Plane) :=
  fderiv ℝ (fun z : Plane × Plane => slack u c z.1 z.2) (p,q) (e,0)
theorem far3aRay {u : Plane → Plane} {c ξ : ℝ} {p q e : Plane} {K : Set Plane}
    (hu : ContDiff ℝ 1 u) (hc : 0 < c) (hk : allowed u c K) (mp : p ∈ K)
    (ne : p ≠ q) (eq : slack u c p q = 0) (he : ‖e‖ = 1)
    (pos : 0 < alongSlack u c p q e) {R : ℝ} (hr : 0 < R)
    (budget : (1/2+ξ)*dist p q / alongSlack u c p q e < R) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ → ∀ y ∈ K, dist y q < δ →
      ∀ ε > 0, slack u c (p+t • e) y < (1/2+ξ)*ε*dist (p+t • e) y → t < R*ε := by
  have n : u p ≠ u q := by
    intro h
    unfold slack at eq
    rw [h,dist_self,sub_zero] at eq
    exact (mul_pos hc (dist_pos.mpr ne)).ne' eq
  let f := fun z : Plane × Plane => slack u c z.1 z.2
  have a : ContDiffAt ℝ 1 (Prod.fst : Plane × Plane → Plane) (p,q) := contDiffAt_fst
  have b : ContDiffAt ℝ 1 (Prod.snd : Plane × Plane → Plane) (p,q) := contDiffAt_snd
  have d : ContDiffAt ℝ 1 f (p,q) :=
    (contDiffAt_const.mul (a.dist ℝ b ne)).sub
      ((hu.contDiffAt.comp _ a).dist ℝ (hu.contDiffAt.comp _ b) n)
  let D := alongSlack u c p q e
  have lt : (1/2+ξ)*dist p q < R*D := (div_lt_iff₀ pos).mp budget
  obtain ⟨m,hm,h⟩ := exists_between ((div_lt_iff₀ hr).mpr
    (show (1/2+ξ)*dist p q < D*R by linarith))
  let B := max m (D/2)
  have bp : 0 < B := lt_max_of_lt_right (half_pos pos)
  have bd : B < D := max_lt h (half_lt_self pos)
  have low : (1/2+ξ)*dist p q < B*R := (div_lt_iff₀ hr).mp (hm.trans_le (le_max_left _ _))
  obtain ⟨δ,hδ,k⟩ := Metric.eventually_nhds_iff.mp
    ((d.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound (sub_pos.mpr bd))
  have g : Continuous (fun z : Plane × Plane => (1/2+ξ)*dist z.1 z.2) := by fun_prop
  obtain ⟨r,hr',l⟩ := Metric.eventually_nhds_iff.mp
    ((g.tendsto (p,q)).eventually (gt_mem_nhds low))
  refine ⟨min δ r,lt_min hδ hr',fun t ht ht' y my hy ε hε bad => ?_⟩
  have j : dist (p+t • e) p = t := by
    rw [dist_self_add_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg ht]
  have G := l (y := (p+t • e,y)) (by rw [Prod.dist_eq,j]; exact max_lt (lt_min_iff.mp ht').2 (lt_min_iff.mp hy).2)
  have w := k (y := ((p+t • e,y),(p,y))) (by
    simp only [Prod.dist_eq,j,dist_self,max_lt_iff]
    exact ⟨⟨(lt_min_iff.mp ht').1,(lt_min_iff.mp hy).1⟩,hδ,(lt_min_iff.mp hy).1⟩)
  have z : (p+t • e,y)-(p,y) = t • (e,(0:Plane)) := by ext <;> simp
  change ‖f (p+t • e,y) - f (p,y) - fderiv ℝ f (p,q) ((p+t • e,y)-(p,y))‖ ≤
    (D-B)*‖(p+t • e,y)-(p,y)‖ at w
  rw [z,map_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,Prod.norm_def,he,norm_zero,
    max_eq_left zero_le_one,mul_one,smul_eq_mul] at w
  change |slack u c (p+t • e) y - slack u c p y - t*D| ≤ _ at w
  have nz : 0 ≤ slack u c p y := sub_nonneg.mpr (by
    simpa only [Real.coe_toNNReal _ hc.le] using hk.2.2.dist_le_mul p mp y my)
  exact lt_of_mul_lt_mul_left (by linarith [(abs_le.mp w).1,mul_lt_mul_of_pos_right G hε]) bp.le
#print axioms far3aRay


