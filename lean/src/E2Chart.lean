import E2Line
import E2Fubini
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem fixedChart8 {σ : ℝ → Plane} {S H : Set Plane} {e : Plane} {A : ℝ → ℝ}
    (ms : MeasurableSet S) (cover : H ⊆ rayMap σ (fun _ => e) '' S)
    (ga : Measurable A) {W : Set ℝ} (mw : MeasurableSet W)
    {K : Set Plane} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {D : ℝ → ℝ} (hd : ∀ t ∈ W, 0 ≤ D t)
    (data : ∀ x ∈ S, x 0 ∈ W ∧ DifferentiableAt ℝ σ (x 0) ∧
      (∃ n : Plane, ‖n‖ = 1 ∧ ⟪n,deriv σ (x 0)⟫ = 0 ∧ |⟪n,e⟫| ≤ 2*A (x 0)) ∧
      |x 1| ≤ D (x 0) ∧ σ (x 0)+x 1 • e ∈ K ∧
      ∀ t ∈ Icc s r, σ (x 0)+x 1 • e-t • e ∉ K) :
    volume H ≤ ∫⁻ t in W, ENNReal.ofReal ((1+2*D t/r)*(2*s)) *
      ENNReal.ofReal (2*A t*‖deriv σ t‖) := by
  refine (fixedArea8 (A := A) ms cover (fun x i => ⟨(data x i).2.1,(data x i).2.2.1⟩)).trans ?_
  let g := fun t => ENNReal.ofReal (2*A t*‖deriv σ t‖)
  have mg : Measurable g :=
    (measurable_const.mul ga |>.mul (measurable_deriv σ).norm).ennreal_ofReal
  rw [fixedFubini8 ms mg,← lintegral_indicator mw]
  apply lintegral_mono
  intro t
  by_cases i : t ∈ W
  · rw [indicator_of_mem i]
    exact mul_le_mul_of_nonneg_right (fixedLine8 (K := K) (σ t) e (hd t i) hr hs
      (fun x j => (data (pair t x) j).2.2.2.1)
      (fun x j => (data (pair t x) j).2.2.2.2.1)
      (fun x j => (data (pair t x) j).2.2.2.2.2)) zero_le
  · have eq : {x : ℝ | pair t x ∈ S} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x j => i (data (pair t x) j).1)
    simp [eq,indicator_of_notMem i]
#print axioms fixedChart8
