import E11
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff
noncomputable section
namespace Morrey

abbrev Bump := ContDiffBump (0 : Plane)
def moll (b : Bump) (φ : Plane → Plane) : Plane → Plane :=
  b.normed volume ⋆[lsmul ℝ ℝ, volume] φ
variable {φ : Plane → Plane} {k : NNReal}
theorem mollSmooth (b : Bump) (hl : LipschitzWith k φ) :
    ContDiff ℝ ∞ (moll b φ) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hl.continuous.locallyIntegrable
theorem mollPer (b : Bump) (hp : Periodic2 φ) : Periodic2 (moll b φ) := by
  intro x n
  unfold moll
  rw [convolution_def,convolution_def]
  apply integral_congr_ae
  filter_upwards with a
  rw [add_sub_right_comm,hp]
theorem mollInt (b : Bump) (hl : LipschitzWith k φ) (x : Plane) :
    Integrable (fun a => b.normed volume a • φ (x-a)) volume :=
  b.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    b.continuous_normed hl.continuous.locallyIntegrable x
theorem mollBound (b : Bump) (hl : LipschitzWith k φ) (x y a : Plane) :
    ‖b.normed volume a • φ (x-a) - b.normed volume a • φ (y-a)‖ ≤
      b.normed volume a * k * ‖x-y‖ := by
  have h := hl.dist_le_mul (x-a) (y-a)
  rw [dist_sub_right,dist_eq_norm,dist_eq_norm] at h
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (b.nonneg_normed _),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (b.nonneg_normed _)
theorem mollLip (b : Bump) (hl : LipschitzWith k φ) : LipschitzWith k (moll b φ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have e (x : Plane) : moll b φ x = ∫ a, b.normed volume a • φ (x-a) := rfl
  rw [dist_eq_norm,e,e,← integral_sub (mollInt b hl x) (mollInt b hl y),dist_eq_norm]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((mollInt b hl x).sub (mollInt b hl y)).norm
    ((b.integrable_normed.mul_const (k:ℝ)).mul_const ‖x-y‖) (mollBound b hl x y)).trans_eq ?_)
  rw [integral_mul_const,integral_mul_const,b.integral_normed,one_mul]
theorem mollDer (b : Bump) (hl : LipschitzWith k φ) (x : Plane) :
    fderiv ℝ (moll b φ) x =
      (b.normed volume ⋆[lsmul ℝ ℝ,volume] (fderiv ℝ φ)) x := by
  let F := fun y a : Plane => b.normed volume a • φ (y-a)
  let D := fun a : Plane => b.normed volume a • fderiv ℝ φ (x-a)
  have hm : AEStronglyMeasurable D volume :=
    (b.continuous_normed.measurable.smul ((measurable_fderiv ℝ φ).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hd : ∀ᵐ a ∂volume, HasFDerivAt (fun y => F y a) (D a) x := by
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (hl.ae_differentiableAt (μ := volume))] with a ha
    have t := ha.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)
    simpa [D,F,Function.comp_def] using! t.const_smul (b.normed volume a)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip' (F := F) (x₀ := x) Filter.univ_mem
    (fun y _ => (mollInt b hl y).aestronglyMeasurable) (mollInt b hl x) hm
    (Eventually.of_forall fun a y _ => mollBound b hl y x a)
    (b.integrable_normed.mul_const (k:ℝ)) hd).2.fderiv
#print axioms mollSmooth
#print axioms mollPer
#print axioms mollInt
#print axioms mollBound
#print axioms mollLip
#print axioms mollDer

def scaleRad (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
def kernel (n : ℕ) : Bump :=
  ⟨scaleRad n / 2,scaleRad n,by unfold scaleRad; positivity,
    by have : 0 < scaleRad n := by unfold scaleRad; positivity
       linarith⟩
theorem radiusLimit : Tendsto scaleRad atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
theorem mollJac (hl : LipschitzWith k φ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => jacobian (moll (kernel n) φ) x) atTop (𝓝 (jacobian φ x)) := by
  have il : LocallyIntegrable (fderiv ℝ φ) volume :=
    (continuous_const (y := (k:ℝ))).locallyIntegrable.mono
      (measurable_fderiv ℝ φ).aestronglyMeasurable (Eventually.of_forall fun x =>
        (norm_fderiv_le_of_lipschitz ℝ hl).trans (le_abs_self _))
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := kernel) (K := 2) radiusLimit
    (Eventually.of_forall fun n => by change scaleRad n ≤ 2*(scaleRad n/2);linarith) il
  filter_upwards [ae_restrict_of_ae h] with x hx
  have ht := (jetC 0).continuousAt.tendsto.comp hx
  simpa only [Function.comp_def,jet,zero_add,jacobian,mollDer _ hl] using ht
#print axioms radiusLimit
#print axioms mollJac
