import TRayMax
import EGain
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem orientRay {d : Plane} (h : d ≠ 0) : positiveDir d ∨ positiveDir (-d) := by
  unfold positiveDir
  simp only [PiLp.neg_apply]
  by_contra! e
  apply h
  ext i
  fin_cases i <;> simp <;> grind

theorem directionFilter {d : ℝ → Plane} (h : Measurable d) :
    MeasurableSet {x | positiveDir (d x)} := by
  have m (i : Fin 2) : Measurable (fun x => d x i) :=
    (show Continuous (fun y : Plane => y i) by fun_prop).measurable.comp h
  change MeasurableSet ({x | 0 < d x 0} ∪ ({x | d x 0 = 0} ∩ {x | 0 < d x 1}))
  exact (measurableSet_lt measurable_const (m 0)).union
    ((measurableSet_eq_fun (m 0) measurable_const).inter (measurableSet_lt measurable_const (m 1)))

theorem gainArea {v : Plane → Plane} {c : ℝ} {K : Set Plane}
    (hc : 0 < c) (hv : LipschitzWith c.toNNReal v) (hk : IsClosed K)
    (P : ℕ → Set Plane) (f : ℕ → Plane → Plane) (D : ℕ → Plane → Op)
    (hm : ∀ i, MeasurableSet (P i))
    (hd : ∀ i x, x ∈ P i → HasFDerivWithinAt (f i) (D i x) (P i) x)
    (hi : ∀ i, InjOn (f i) (P i))
    (dis : ∀ i j, i ≠ j → Disjoint (f i '' P i) (f j '' P j))
    (sub : (⋃ i, f i '' P i) ⊆ Kᶜ ∩ cell) :
    (∑' i, ∫ x in P i, |(D i x).det| * (c + (jacobian v (f i x)).det/c)) ≤
      outsideGain v c K := by
  unfold outsideGain μ
  rw [Measure.restrict_restrict hk.measurableSet.compl]
  apply chartGain P f D _ (fun x => c + (jacobian v x).det/c) hm hd hi dis sub
  · have a := plusI (integrable_const (μ := μ) c) ((detInt hv).div_const c)
    exact (show IntegrableOn (fun x => c + (jacobian v x).det/c) cell volume from a).mono_set
      inter_subset_right
  apply Eventually.of_forall
  intro x
  change 0 ≤ c + (jacobian v x).det / c
  rw [← xyDet]
  have l := (jacBound hv x).trans_eq (Real.coe_toNNReal _ hc.le)
  have z := Xnn (jacobian v x)
  have y : -c ≤ Y (jacobian v x) := by
    unfold X at l
    unfold Y
    linarith [(nn (jacobian v x)).1]
  have a := (le_div_iff₀ hc).mpr (show -c*c ≤ X (jacobian v x)*Y (jacobian v x) by
    nlinarith [mul_le_mul_of_nonneg_left y z])
  linarith
#print axioms orientRay
#print axioms directionFilter
#print axioms gainArea

