import IWindow
open MeasureTheory Filter Topology Set
noncomputable section
namespace Morrey
theorem iterInt (f : Plane → ℝ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ x in I, ∫ y in I, f (pair x y) := by
  let e : ℝ × ℝ ≃ᵐ Plane := MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 _)
  have he : MeasurePreserving e := (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm _)
  have ep (x y : ℝ) : e (x,y) = pair x y := by ext i;fin_cases i <;> rfl
  have eq : e ⁻¹' cell = I ×ˢ I := by
    ext ⟨x,y⟩
    rw [mem_preimage,ep]
    exact Fin.forall_fin_two
  unfold μ
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding f cell,eq,Measure.volume_eq_prod,
    ← Measure.prod_restrict,integral_prod]
  · simp only [ep]
  · rw [Measure.prod_restrict,← Measure.volume_eq_prod,← eq]
    exact ((he.restrict_preimage cellMeas).integrable_comp_emb e.measurableEmbedding).mpr
      hf

theorem movePeriod {f : Plane → ℝ} (hf : Integrable f μ) (hp : Per f) (a : Plane) (ha : Integrable (fun x => f (x+a)) μ) :
    (∫ x, f (x+a) ∂μ) = ∫ x, f x ∂μ := by
  rw [iterInt (fun x => f (x+a)) ha,iterInt f hf]
  let g := fun x => ∫ y in I, f (pair x y)
  have hx : Function.Periodic g 1 := by
    intro x
    have e (y : ℝ) : pair (x+1) y = pair x y + shift ![1,0] := by
      ext i;fin_cases i <;> simp [pair,shift]
    unfold g
    simp_rw [e,hp _ ![1,0]]
  refine Eq.trans ?_ (oneShift hx (a 0))
  apply integral_congr_ae
  filter_upwards with x
  have hy : Function.Periodic (fun y => f (pair (x+a 0) y)) 1 := by
    intro y
    have e : pair (x+a 0) (y+1) = pair (x+a 0) y + shift ![0,1] := by
      ext i;fin_cases i <;> simp [pair,shift]
    exact (congrArg f e).trans (hp _ _)
  have e (y : ℝ) : pair x y + a = pair (x+a 0) (y+a 1) := by
    ext i;fin_cases i <;> rfl
  simp_rw [e]
  exact oneShift hy (a 1)

theorem periodSet (S : Set Plane) (m : MeasurableSet S) (p : PerSet S)
    {g : Plane → ℝ} (cg : Continuous g) (pg : Per g) (a : Plane) :
    (∫ x in S, g x ∂μ) =
      ∫ x in S ∩ (fun x => x+a) ⁻¹' cell, g x := by
  let f := S.indicator g
  have j : Per f := by
    intro x n
    have e : x+shift n ∈ S ↔ x ∈ S := by
      refine ⟨fun h => ?_,fun h => p x h n⟩
      have i := p _ h (-n)
      rwa [show shift (-n) = -shift n by ext j;simp [shift],← sub_eq_add_neg,add_sub_cancel_right] at i
    by_cases h : x ∈ S
    · exact (indicator_of_mem (e.mpr h) g).trans ((pg x n).trans (indicator_of_mem h g).symm)
    exact (indicator_of_notMem (mt e.mp h) g).trans (indicator_of_notMem h g).symm
  have i : Integrable f μ := (cg.continuousOn.integrableOn_compact compactCell).indicator m
  have k : Integrable (fun x => f (x+ -a)) μ := by
    have h : Integrable (fun x => g (x+ -a)) μ :=
      (cg.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact compactCell
    exact h.indicator (m.preimage (measurable_id.add_const _))
  rw [← integral_indicator m,← movePeriod i j (-a) k]
  have d : MeasurableSet ((fun x => x+a) ⁻¹' cell) := cellMeas.preimage (measurable_id.add_const _)
  rw [← Measure.restrict_restrict m,← integral_indicator m]
  have t := measurePreserving_add_right volume (-a)
  change (∫ x in cell, f (x+ -a)) = ∫ x in (fun x => x+a) ⁻¹' cell, f x
  rw [← t.setIntegral_preimage_emb (measurableEmbedding_addRight (-a)) f _]
  simp only [preimage_preimage,neg_add_cancel_right]
  rfl

#print axioms iterInt
#print axioms movePeriod
#print axioms periodSet

