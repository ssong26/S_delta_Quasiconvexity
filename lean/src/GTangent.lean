import GEndpoint
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem sliceMinimum (S : Set ℝ) :
    ∀ᵐ x ∂volume, x ∈ S → ∀ (f : ℝ → ℝ) (a : ℝ), HasDerivAt f a x →
      (∀ y ∈ S, f x ≤ f y) → a = 0 := by
  have l : ∀ᵐ x ∂volume, ¬(x ∈ S ∧ 𝓝[S ∩ Iio x] x = ⊥) :=
    ae_iff.mpr (by simpa using (countable_setOfPred_isolated_left_within (s := S)).measure_zero volume)
  have r : ∀ᵐ x ∂volume, ¬(x ∈ S ∧ 𝓝[S ∩ Ioi x] x = ⊥) :=
    ae_iff.mpr (by simpa using (countable_setOfPred_isolated_right_within (s := S)).measure_zero volume)
  filter_upwards [l,r] with x b c m f a d h
  haveI : NeBot (𝓝[S ∩ Iio x] x) := ⟨fun e => b ⟨m,e⟩⟩
  haveI : NeBot (𝓝[S ∩ Ioi x] x) := ⟨fun e => c ⟨m,e⟩⟩
  obtain ⟨i,j⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp d
  apply le_antisymm
  · apply le_of_tendsto (i.mono_left (nhdsWithin_mono x (inter_subset_right (s := S))))
    filter_upwards [self_mem_nhdsWithin] with y my
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h y my.1)) (sub_nonpos.mpr (le_of_lt my.2))
  · apply ge_of_tendsto (j.mono_left (nhdsWithin_mono x (inter_subset_right (s := S))))
    filter_upwards [self_mem_nhdsWithin] with y my
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (h y my.1)) (sub_nonneg.mpr (le_of_lt my.2))

theorem endpointTangent {u : Plane → Plane} {K : Set Plane} {c : ℝ}
    (hs : ContDiff ℝ 1 u) (hc : 0 < c) (hk : allowed u c K)
    {S : Set ℝ} {p : ℝ → Plane} (mp : MapsTo p S K) :
    ∀ᵐ x ∂volume, x ∈ S → ∀ d : Plane, HasDerivAt p d x →
      ∀ q ∈ K, p x ≠ q → slack u c (p x) q = 0 →
        fderiv ℝ (fun y => slack u c y q) (p x) d = 0 := by
  filter_upwards [sliceMinimum S] with x h m d dx q b n s
  have l : u (p x) ≠ u q := dist_pos.mp ((mul_pos hc (dist_pos.mpr n)).trans_eq
    (sub_eq_zero.mp s))
  have df : DifferentiableAt ℝ (fun y => slack u c y q) (p x) :=
    ((differentiableAt_const c).mul (differentiableAt_id.dist ℝ (differentiableAt_const q) n)).sub
      ((hs.differentiable one_ne_zero _).dist ℝ (differentiableAt_const (u q)) l)
  apply h m _ _ (df.hasFDerivAt.comp_hasDerivAt x dx)
  intro y my
  have i := hk.2.2.dist_le_mul _ (mp my) q b
  rw [Real.coe_toNNReal _ hc.le] at i
  simpa only [Function.comp_apply,s] using (show slack u c (p x) q ≤ slack u c (p y) q by
    rw [s];exact sub_nonneg.mpr i)
#print axioms sliceMinimum
#print axioms endpointTangent
