import LJac
open Set Metric MeasureTheory Filter Topology
noncomputable section
namespace Morrey
def capStrip (W : Set ℝ) (R : ℝ → ℝ) := {x : Plane | x 0 ∈ W ∧ x 1 ∈ Ioc 0 (R (x 0))}
theorem capFubini {W : Set ℝ} {R : ℝ → ℝ} {G : Plane → ℝ}
    (ms : MeasurableSet W) (mt : MeasurableSet (capStrip W R))
    (nn : ∀ w ∈ W, 0 ≤ R w) (ig : IntegrableOn G (capStrip W R)) :
    let cost := fun w => ∫ r in (0:ℝ)..R w, G (pair w r)
    IntegrableOn cost W ∧ (∫ w in W, cost w) = ∫ x in capStrip W R, G x := by
  intro cost
  let f := (capStrip W R).indicator G
  have j : Integrable f volume := (integrable_indicator_iff mt).mpr ig
  have k := (planePairMP.integrable_comp_emb planePair.measurableEmbedding).mpr j
  have a : W.indicator cost =ᵐ[volume] fun w => ∫ r, f (planePair (w,r)) := by
    filter_upwards with w
    by_cases h : w ∈ W
    · rw [indicator_of_mem h]
      unfold cost
      rw [intervalIntegral.integral_of_le (nn w h),← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with r
      rw [planePairEq]
      by_cases p : r ∈ Ioc 0 (R w)
      · exact (indicator_of_mem p _).trans (indicator_of_mem
          (show pair w r ∈ capStrip W R from ⟨h,p⟩) G).symm
      · exact (indicator_of_notMem p _).trans (indicator_of_notMem
          (show pair w r ∉ capStrip W R from fun e => p e.2) G).symm
    · rw [indicator_of_notMem h]
      have z (r) : f (planePair (w,r)) = 0 := by
        rw [planePairEq]
        exact indicator_of_notMem (show pair w r ∉ capStrip W R from fun e => h e.1) _
      simp [z]
  constructor
  · exact (integrable_indicator_iff ms).mp (k.integral_prod_left.congr a.symm)
  rw [← integral_indicator ms,← integral_indicator mt,integral_congr_ae a,
    ← planePairMP.integral_comp' f]
  exact (integral_prod _ k).symm
#print axioms capFubini
