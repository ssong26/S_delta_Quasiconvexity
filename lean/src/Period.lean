import Cone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey

def pair (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
abbrev I := Icc (0:ℝ) 1
theorem iter (f : Plane → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂μ) = ∫ x in I, ∫ y in I, f (pair x y) := by
  let e : ℝ × ℝ ≃ᵐ Plane := MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 _)
  have he : MeasurePreserving e := (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm _)
  have ep (x y : ℝ) : e (x,y) = pair x y := by ext i;fin_cases i <;> rfl
  have eq : e ⁻¹' cell = I ×ˢ I := by
    ext ⟨x,y⟩
    rw [mem_preimage,ep]
    exact Fin.forall_fin_two
  unfold μ
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding f cell,eq,Measure.volume_eq_prod,
    ← Measure.prod_restrict,integral_prod]
  · simp only [ep]
  · rw [Measure.prod_restrict,← Measure.volume_eq_prod,← eq]
    exact ((he.restrict_preimage cellMeas).integrable_comp_emb e.measurableEmbedding).mpr
      ((inH hf).integrable (by norm_num))
theorem oneShift {g : ℝ → ℝ} (hg : Function.Periodic g 1) (a : ℝ) :
    (∫ t in I, g (t+a)) = ∫ t in I, g t := by
  unfold I
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right,zero_add,add_comm 1]
  simpa using hg.intervalIntegral_add_eq a 0
theorem periodIntegral {f : Plane → ℝ} (hf : Continuous f) (hp : Per f) (a : Plane) :
    (∫ x, f (x+a) ∂μ) = ∫ x, f x ∂μ := by
  rw [iter (fun x => f (x+a)) (hf.comp (continuous_id.add continuous_const)),iter f hf]
  let g := fun x => ∫ y in I, f (pair x y)
  have hx : Function.Periodic g 1 := by
    intro x
    have e (y : ℝ) : pair (x+1) y = pair x y + shift ![1,0] := by
      ext i;fin_cases i <;> simp [pair,shift]
    unfold g
    simp_rw [e,hp _ ![1,0]]
  refine Eq.trans ?_ (oneShift hx (a 0))
  apply integral_congr_ae
  filter_upwards with x
  have hy : Function.Periodic (fun y => f (pair (x+a 0) y)) 1 := by
    intro y
    have e : pair (x+a 0) (y+1) = pair (x+a 0) y + shift ![0,1] := by
      ext i;fin_cases i <;> simp [pair,shift]
    exact (congrArg f e).trans (hp _ _)
  have e (y : ℝ) : pair x y + a = pair (x+a 0) (y+a 1) := by
    ext i;fin_cases i <;> rfl
  simp_rw [e]
  exact oneShift hy (a 1)
theorem mass (c : ℝ) : (∫ _ : Plane, c ∂μ) = c := by
  rw [iter _ continuous_const]
  simp [I]
#print axioms iter
#print axioms oneShift
#print axioms periodIntegral
#print axioms mass



