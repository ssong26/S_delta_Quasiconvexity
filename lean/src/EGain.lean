import EDrop
import ECross
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set
noncomputable section
namespace Morrey
theorem affineGain (a b m n : ℝ) :
    (∫ r in (-a)..b, m + n*r) = (a+b)/2 * ((m+n*(-a))+(m+n*b)) := by
  have i : IntervalIntegrable (fun r : ℝ => n*r) volume (-a) b :=
    (show Continuous (fun r : ℝ => n*r) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const) i,

    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,integral_id]
  ring
theorem chartGain (W : ℕ → Set Plane) (F : ℕ → Plane → Plane)
    (D : ℕ → Plane → Op) (O : Set Plane) (g : Plane → ℝ)
    (hm : ∀ i, MeasurableSet (W i))
    (hd : ∀ i x, x ∈ W i → HasFDerivWithinAt (F i) (D i x) (W i) x)
    (hi : ∀ i, InjOn (F i) (W i))
    (dis : ∀ i j, i ≠ j → Disjoint (F i '' W i) (F j '' W j))
    (sub : (⋃ i, F i '' W i) ⊆ O)
    (ig : IntegrableOn g O volume) (nn : 0 ≤ᵐ[volume.restrict O] g) :
    (∑' i, ∫ x in W i, |(D i x).det| * g (F i x)) ≤ ∫ x in O, g x := by
  have m (i) := measurable_image_of_fderivWithin (hm i) (hd i) (hi i)
  have l := setIntegral_mono_set ig nn (Filter.Eventually.of_forall sub)
  rw [integral_iUnion m (fun {i j} h => dis i j h) (ig.mono_set sub)] at l
  apply le_trans (le_of_eq ?_) l
  apply tsum_congr
  intro i
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (hm i) (hd i) (hi i)]
  simp only [smul_eq_mul]
#print axioms affineGain
#print axioms chartGain

