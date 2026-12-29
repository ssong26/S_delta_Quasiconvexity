import Period
import Mathlib.Analysis.Calculus.FDeriv.Measurable
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
local notation "Field" => (Plane → ℝ)
def der (f : Field) (a x : Plane) := fderiv ℝ f x a
def DQ (f : Field) (a : Plane) (t : ℝ) (x : Plane) := t⁻¹ * (f (x+t • a)-f x)
variable {f g : Field} {K M : NNReal}
theorem ci (h : Continuous f) : Integrable f μ := (inH h).integrable (by norm_num)
theorem dm (f : Field) (a : Plane) : Measurable (der f a) := measurable_fderiv_apply_const ℝ f a
theorem db (hf : LipschitzWith K f) (a x : Plane) : ‖der f a x‖ ≤ K * ‖a‖ :=
  ((fderiv ℝ f x).le_opNorm a).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
theorem di (hf : LipschitzWith K f) (a : Plane) : Integrable (der f a) μ :=
  (integrable_const _).mono' (dm f a).aestronglyMeasurable (Eventually.of_forall (db hf a))
theorem dpi (hf : LipschitzWith K f) (hg : LipschitzWith M g) (a b : Plane) :
    Integrable (fun x => der f a x * der g b x) μ := by
  apply (integrable_const ((K:ℝ)*‖a‖*((M:ℝ)*‖b‖))).mono' ((dm f a).mul (dm g b)).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul (db hf a x) (db hg b x) (norm_nonneg _) (by positivity)
theorem dqc (hf : Continuous f) (a : Plane) (t : ℝ) : Continuous (DQ f a t) := by unfold DQ; fun_prop
theorem dqb (hf : LipschitzWith K f) (a x : Plane) {t : ℝ} (ht : t ≠ 0) :
    ‖DQ f a t x‖ ≤ (K:ℝ) * ‖a‖ := by
  have h := hf.dist_le_mul (x+t • a) x
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul] at h
  rw [DQ,norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ht)]
  exact h.trans_eq (by ring)
theorem dql (hf : LipschitzWith K f) (a : Plane) :
    ∀ᵐ x ∂μ, Tendsto (fun t => DQ f a t x) (𝓝[≠] 0) (𝓝 (der f a x)) := by
  filter_upwards [ae_restrict_of_ae (rademacher f hf)] with x h
  exact (h.hasFDerivAt.hasLineDerivAt a).tendsto_slope_zero
theorem productLimit (hf : LipschitzWith K f) (hg : LipschitzWith M g) (a b : Plane) :
    Tendsto (fun t => ∫ x, DQ f a t x * DQ g b t x ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ x, der f a x * der g b x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (K:ℝ)*‖a‖*((M:ℝ)*‖b‖))
  · exact Eventually.of_forall fun t => ((dqc hf.continuous a t).mul (dqc hg.continuous b t)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul (dqb hf a x ht) (dqb hg b x ht) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · filter_upwards [dql hf a,dql hg b] with x h k
    exact h.mul k
theorem meanZero (hf : LipschitzWith K f) (hp : Per f) (a : Plane) :
    (∫ x, der f a x ∂μ) = 0 := by
  have t : Tendsto (fun t => ∫ x, DQ f a t x ∂μ) (𝓝[≠] 0) (𝓝 (∫ x, der f a x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (K:ℝ)*‖a‖)
    · exact Eventually.of_forall fun t => (dqc hf.continuous a t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall fun x => dqb hf a x ht
    · exact integrable_const _
    · exact dql hf a
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards with t
  unfold DQ
  rw [integral_const_mul,integral_sub (ci (show Continuous (fun x => f (x+t • a)) by
    exact hf.continuous.comp (continuous_id.add continuous_const))) (ci hf.continuous),
    periodIntegral hf.continuous hp,sub_self,mul_zero]

def inc (f : Field) (a x : Plane) := f (x+a)-f x
theorem ic (hf : Continuous f) (a : Plane) : Continuous (inc f a) := by unfold inc;fun_prop
theorem ip (hp : Per f) (a : Plane) : Per (inc f a) := by
  intro x n
  unfold inc
  rw [add_right_comm,hp,hp]
theorem adj (hf : Continuous f) (hg : Continuous g) (hp : Per f) (hq : Per g) (a : Plane) :
    (∫ x, inc f a x * g x ∂μ) = ∫ x, f x * inc g (-a) x ∂μ := by
  have T := periodIntegral (f := fun x => f x * g (x + -a))
    (by fun_prop) (fun x n => by dsimp;rw [hp,add_right_comm,hq]) a
  simp only [add_neg_cancel_right] at T
  unfold inc
  simp_rw [sub_mul,mul_sub]
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
    integral_sub (ci (by fun_prop)) (ci (by fun_prop)),T]
theorem cross (hf : Continuous f) (hg : Continuous g) (hp : Per f) (hq : Per g) (a b : Plane) :
    (∫ x, inc f a x * inc g b x ∂μ) = ∫ x, inc f (-b) x * inc g (-a) x ∂μ := by
  rw [adj hf (ic hg b) hp (ip hq b),adj hf (ic hg (-a)) hp (ip hq (-a)),neg_neg]
  apply integral_congr_ae
  filter_upwards with x
  unfold inc
  rw [add_right_comm x (-a) b]
  ring
theorem factor (f g : Field) (a b : Plane) (t : ℝ) :
    (∫ x, DQ f a t x * DQ g b t x ∂μ) =
    (t⁻¹)^2 * ∫ x, inc f (t • a) x * inc g (t • b) x ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold DQ inc;ring
theorem mixed (hf : LipschitzWith K f) (hg : LipschitzWith M g) (hp : Per f) (hq : Per g)
    (a b : Plane) : (∫ x, der f a x * der g b x ∂μ) = ∫ x, der f b x * der g a x ∂μ := by
  have h := productLimit hf hg (-b) (-a)
  simp only [der,map_neg,neg_mul_neg] at h
  refine tendsto_nhds_unique (productLimit hf hg a b) (h.congr' ?_)
  filter_upwards with t
  rw [factor,factor,smul_neg,smul_neg,cross hf.continuous hg.continuous hp hq,neg_neg,neg_neg]
theorem energy (hf : LipschitzWith K f) (hg : LipschitzWith M g) (hp : Per f) (hq : Per g)
    (hv : ∀ a, (∫ x, f x * inc g a x ∂μ) ≤ 0) (a : Plane) :
    0 ≤ ∫ x, der f a x * der g a x ∂μ := by
  refine ge_of_tendsto (productLimit hf hg a a) (Eventually.of_forall fun t => ?_)
  rw [factor,adj hf.continuous (ic hg.continuous _) hp (ip hq _)]
  apply mul_nonneg (sq_nonneg _)
  have e : inc (inc g (t • a)) (-(t • a)) = fun x => -inc g (-(t • a)) x - inc g (t • a) x := by
    ext x;unfold inc;rw [neg_add_cancel_right];ring
  rw [e]
  simp_rw [mul_sub,mul_neg]
  rw [integral_sub (ci (by have := hf.continuous; have := ic hg.continuous (-(t • a)); fun_prop))
    (ci (by have := hf.continuous; have := ic hg.continuous (t • a); fun_prop)),integral_neg]
  linarith [hv (-(t • a)),hv (t • a)]

#print axioms ci
#print axioms dm
#print axioms db
#print axioms di
#print axioms dpi
#print axioms dqc
#print axioms dqb
#print axioms dql
#print axioms productLimit
#print axioms meanZero
#print axioms ic
#print axioms ip
#print axioms adj
#print axioms cross
#print axioms factor
#print axioms mixed
#print axioms energy

