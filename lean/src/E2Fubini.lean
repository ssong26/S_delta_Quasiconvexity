import E2Area
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem fixedFubini8 {S : Set Plane} (ms : MeasurableSet S)
    {g : ℝ → ENNReal} (mg : Measurable g) :
    (∫⁻ x in S, g (x 0)) =
      ∫⁻ t : ℝ, volume {r : ℝ | pair t r ∈ S} * g t := by
  let h := S.indicator (fun x => g (x 0))
  have mh : Measurable h := (mg.comp (by fun_prop : Measurable (fun x : Plane => x 0))).indicator ms
  rw [← lintegral_indicator ms]
  change (∫⁻ x, h x) = _
  conv_lhs => rw [← planePairMP.map_eq,lintegral_map mh planePairMP.measurable,
    lintegral_prod (fun z => h (planePair z)) (by exact (mh.comp planePairMP.measurable).aemeasurable)]
  apply lintegral_congr
  intro t
  have a : (fun r => h (planePair (t,r))) =
      {r : ℝ | pair t r ∈ S}.indicator (fun _ => g t) := by
    funext r
    unfold h
    rw [planePairEq]
    by_cases l : pair t r ∈ S
    · rw [indicator_of_mem l,indicator_of_mem (show r ∈ {r : ℝ | pair t r ∈ S} from l)]
      rfl
    · rw [indicator_of_notMem l,indicator_of_notMem (show r ∉ {r : ℝ | pair t r ∈ S} from l)]
  have m : MeasurableSet {r : ℝ | pair t r ∈ S} :=
    ms.preimage (show Measurable (fun r => pair t r) from
      by simpa only [planePairEq] using (show Measurable (fun r => planePair (t,r)) by fun_prop))
  rw [a,lintegral_indicator m,setLIntegral_const,mul_comm]
#print axioms fixedFubini8
