import TCopies
import ELayer
open Filter Topology MeasureTheory Metric Set
noncomputable section
namespace Morrey

theorem edgeLimit {K : Set Plane} (hk : IsClosed K) {e : Plane} (he : ‖e‖ = 1)
    {r C : ℝ} (hr : 0 < r) (hc : 0 < C) (W : ℝ → Set Plane)
    (m : ∀ ε, MeasurableSet (W ε)) (sub : ∀ ε, W ε ⊆ cell ∩ K)
    (away : ∀ p, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ W ε, C*ε < dist x p) :
    Tendsto (fun ε => volume.real (W ε ∩ edge K e r (C*ε)) / ε) (𝓝[>] 0) (𝓝 0) := by
  classical
  let S := fun ε => W ε ∩ edge K e r (C*ε)
  have ms (ε) : MeasurableSet (S ε) := edgeMeas hk (m ε) ((sub ε).trans inter_subset_left) _ _ _
  obtain ⟨M,hM⟩ := (isBounded_iff_subset_closedBall (0 : Plane)).mp compactCell.isBounded
  let B := closedBall (0 : Plane) (M+r)
  let U := fun ε => copies (S ε) e r (C*ε)
  have bd (ε : ℝ) (p : 0 < ε) : U ε ⊆ B ∧ r/(C*ε)*volume.real (S ε) ≤ volume.real (U ε) :=
    copiesBound (ms ε) he hr (mul_pos hc p) hM (K := K)
      (fun _ l => ⟨sub ε l.1,fun _ a b => l.2 _ ⟨a,b⟩⟩)
  have mu (ε) : MeasurableSet (U ε) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (ms ε).preimage (measurable_id.add_const _)
  have vanish := copiesVanish hk he hr hc S (fun ε _ l => (sub ε l.1).2)
    (fun _ _ l => l.2) (fun p => (away p).mono fun _ a _ b => a _ b.1)
  let one := fun _ : Plane => (1:ℝ)
  have lim : Tendsto (fun ε => volume.real (U ε)) (𝓝[>] 0) (𝓝 0) := by
    have l : Tendsto (fun ε => ∫ x, (U ε).indicator one x) (𝓝[>] (0:ℝ))
        (𝓝 (∫ _ : Plane, (0:ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence (B.indicator one)
      · exact Eventually.of_forall fun ε => aestronglyMeasurable_const.indicator (mu ε)
      · filter_upwards [self_mem_nhdsWithin] with ε p
        filter_upwards with x
        by_cases h : x ∈ U ε
        · simp [h,(bd ε p).1 h,one]
        · simp only [indicator_of_notMem h,norm_zero]
          exact indicator_nonneg (fun _ _ => zero_le_one) _
      · exact (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
          measurableSet_closedBall
      · filter_upwards with x
        apply tendsto_const_nhds.congr'
        filter_upwards [vanish x] with ε h
        exact (indicator_of_notMem h one).symm
    simpa only [one,integral_indicator (mu _),setIntegral_const,smul_eq_mul,mul_one,integral_zero] using l
  have l := (lim.mul_const C).div_const r
  rw [zero_mul,zero_div] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
  · filter_upwards [self_mem_nhdsWithin] with ε p
    exact div_nonneg measureReal_nonneg (le_of_lt p)
  filter_upwards [self_mem_nhdsWithin] with ε p
  have a : 0 < ε := p
  have b := (bd ε a).2
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hc a)] at b
  change volume.real (S ε) / ε ≤ volume.real (U ε) * C / r
  rw [div_le_div_iff₀ a hr]
  linarith
#print axioms edgeLimit
