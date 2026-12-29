import LDepth
import Mathlib.MeasureTheory.Covering.DensityTheorem
open Set Metric MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem arcDensity (S : Set ℝ) (ms : MeasurableSet S) {ν : ℝ} (hn : 0 < ν) :
    ∀ᵐ x ∂volume.restrict S, ∃ δ > (0:ℝ), ∀ y : ℝ, dist y x < δ →
      infDist y S ≤ ν*dist y x := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S ν⁻¹,
    ae_restrict_mem ms] with x h mx
  have t : Tendsto (fun y : ℝ => ν*dist y x) (𝓝[≠] x) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have j : Continuous (fun y : ℝ => ν*dist y x) := by fun_prop
      simpa using (j.continuousAt (x := x)).continuousWithinAt (s := {x}ᶜ)
        |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_pos hn (dist_pos.mpr hy)
  have j := h (fun y => y) _ t (Eventually.of_forall fun y => by
    rw [mem_closedBall,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul,dist_comm])
  have b := j.eventually (lt_mem_nhds (show (0:ENNReal) < 1 from zero_lt_one))
  obtain ⟨δ,hd,p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp b)
  refine ⟨δ,hd,?_⟩
  intro y d
  by_cases e : y = x
  · subst y
    simpa using (infDist_le_dist_of_mem (x := x) mx)
  have a := p d e
  have n : (S ∩ closedBall y (ν*dist y x)).Nonempty := by
    by_contra! l
    simp [l] at a
  obtain ⟨z,m,v⟩ := n
  exact (infDist_le_dist_of_mem m).trans (by rw [dist_comm];exact mem_closedBall.mp v)
#print axioms arcDensity
