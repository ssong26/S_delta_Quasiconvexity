import E2Band
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem sumDirections8 {H E : Set Plane} {I : Finset Plane}
    {V : Plane → Set Plane} {S : Plane → Set Plane}
    (sub : H ⊆ ⋃ e ∈ I, V e)
    (me : ∀ e ∈ I, MeasurableSet (S e))
    {g : Plane → ENNReal} (mg : Measurable g) {b : ENNReal} {N : ℕ}
    (count : ∀ p, ∀ J : Finset Plane, J ⊆ I → (∀ e ∈ J, p ∈ S e) → J.card ≤ N)
    (cost : ∀ e ∈ I, volume (V e) ≤ b * ∫⁻ s in S e ∩ E, g s ∂μH[1]) :
    volume H ≤ b*N * ∫⁻ s in E, g s ∂μH[1] := by
  classical
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have l : ∀ e ∈ I, volume (V e) ≤ b * ∫⁻ s in E, (S e).indicator g s ∂μH[1] := by
    intro e i
    rw [setLIntegral_indicator (me e i)]
    exact cost e i
  refine (Finset.sum_le_sum l).trans ?_
  rw [← Finset.mul_sum,← lintegral_finsetSum I (f := fun e => (S e).indicator g)
    (fun e i => mg.indicator (me e i)),mul_assoc,← lintegral_const_mul _ mg]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply lintegral_mono
  intro p
  let J := I.filter (fun e => p ∈ S e)
  have c := count p J (Finset.filter_subset _ _) (fun e i => (Finset.mem_filter.mp i).2)
  calc
    _ = ∑ _e ∈ J, g p := by unfold J;rw [Finset.sum_filter];simp only [Set.indicator]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) zero_le
#print axioms sumDirections8
