import GammaEigen
import Mathlib.Analysis.InnerProductSpace.Calculus
open Set MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
theorem jacAct8 (u : Plane → Plane) (x z : Plane) :
    action (jacobian u x) z = fderiv ℝ u x z := by
  have e : z 0 • e0 + z 1 • e1 = z := by
    ext i;fin_cases i <;> simp [e0,e1,pair]
  conv => rhs;rw [← e]
  rw [map_add,map_smul,map_smul]
  ext i
  fin_cases i <;> simp [action,pair,jacobian] <;> ring

theorem smoothTau {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) {p : Plane}
    (gap : |Y (jacobian u p)| < X (jacobian u p)) :
    ∃ τ : Plane → Plane, ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 τ x ∧ ‖τ x‖ = 1 ∧
      ‖fderiv ℝ u x (τ x)‖ = X (jacobian u x) := by
  obtain ⟨j,n⟩ := eigen8Exists _ gap
  let v := fun x => eigen8 (jacobian u x) j
  have h : ContDiff ℝ 2 (fderiv ℝ u) :=
    (contDiff_infty_iff_fderiv.mp hs).2.of_le (by simp)
  have a (i k : Fin 2) : ContDiffAt ℝ 2 (fun x => jacobian u x i k) p := by
    fin_cases i <;> fin_cases k <;> simp [jacobian] <;> fun_prop
  have b (i) : ContDiffAt ℝ 2 (fun x => diag8 (jacobian u x) i) p :=
    (((levelSmoothTwo hs gap).pow 2).sub ((a 0 i).pow 2)).sub ((a 1 i).pow 2)
  have o : ContDiffAt ℝ 2 (fun x => off8 (jacobian u x)) p :=
    ((a 0 0).mul (a 0 1)).add ((a 1 0).mul (a 1 1))
  have sv : ContDiffAt ℝ 2 v p := by
    unfold v eigen8
    cases j
    · exact (o.smul contDiffAt_const).add ((b 0).smul contDiffAt_const)
    · exact ((b 1).smul contDiffAt_const).add (o.smul contDiffAt_const)
  let τ := fun x => ‖v x‖⁻¹ • v x
  have t : ContDiffAt ℝ 2 τ p := ((sv.norm ℝ n).inv (norm_ne_zero_iff.mpr n)).smul sv
  refine ⟨τ,?_⟩
  filter_upwards [t.eventually (by simp),sv.continuousAt.eventually_ne n] with x cx nx
  have z := norm_ne_zero_iff.mpr nx
  refine ⟨cx,?_,?_⟩
  · unfold τ;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ z]
  · have y : ‖fderiv ℝ u x (v x)‖ = X (jacobian u x)*‖v x‖ := by
      rw [← jacAct8];exact eigen8Top _ _
    unfold τ
    rw [map_smul,norm_smul,y,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    field_simp
#print axioms jacAct8
#print axioms smoothTau

