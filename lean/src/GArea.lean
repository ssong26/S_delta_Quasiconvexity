import FTrace
open Set MeasureTheory
noncomputable section
namespace Morrey
theorem sliceDomination {S T : Set ℝ} {f : ℝ → ℝ} {D : ℝ → ℝ →L[ℝ] ℝ}
    (ms : MeasurableSet S) (mf : Measurable f) (cover : T ⊆ f '' S)
    (d : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x) :
    volume.restrict T ≤ Measure.map f ((volume.restrict S).withDensity
      (fun x => ENNReal.ofReal |(D x).det|)) := by
  refine Measure.le_iff.mpr ?_
  intro U m
  rw [Measure.restrict_apply m,Measure.map_apply mf m,withDensity_apply _ (mf m),
    Measure.restrict_restrict (mf m)]
  have sub : U ∩ T ⊆ f '' (f ⁻¹' U ∩ S) := by
    rintro y ⟨a,b⟩
    obtain ⟨x,h,rfl⟩ := cover b
    exact ⟨x,⟨a,h⟩,rfl⟩
  exact (measure_mono sub).trans
    (addHaar_image_le_lintegral_abs_det_fderiv volume ((mf m).inter ms)
      (fun x h => (d x h.2).mono inter_subset_right))

theorem sliceWeighted {S T : Set ℝ} {f : ℝ → ℝ} {D : ℝ → ℝ →L[ℝ] ℝ}
    (ms : MeasurableSet S) (mf : Measurable f) (cover : T ⊆ f '' S)
    (d : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x)
    (md : Measurable (fun x => ENNReal.ofReal |(D x).det|))
    {g : ℝ → ENNReal} (mg : Measurable g) :
    (∫⁻ z in T, g z) ≤ ∫⁻ x in S, ENNReal.ofReal |(D x).det| * g (f x) := by
  refine (lintegral_mono' (sliceDomination ms mf cover d) (le_refl g)).trans_eq ?_
  rw [lintegral_map mg mf,lintegral_withDensity_eq_lintegral_mul _ md (show Measurable (fun x => g (f x)) from mg.comp mf)]
  rfl
#print axioms sliceDomination
#print axioms sliceWeighted


