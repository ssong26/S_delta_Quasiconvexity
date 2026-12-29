import LFubini
import LEnvelope
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey

theorem capImage {u : Plane → Plane} {c : ℝ} {σ τ : ℝ → Plane} {W : Set ℝ} {R : ℝ → ℝ}
    (ms : MeasurableSet W) (mt : MeasurableSet (capStrip W R))
    (nn : ∀ w ∈ W, 0 ≤ R w)
    (d : ∀ w ∈ W, DifferentiableAt ℝ σ w ∧ DifferentiableAt ℝ τ w)
    (inj : InjOn (rayMap σ τ) (capStrip W R))
    (ig : IntegrableOn (fun x => max 0 (-Gc c (jacobian u x))) (rayMap σ τ '' capStrip W R)) :
    let cost := fun w => ∫ r in (0:ℝ)..R w, rayPrice u c σ τ w r * rayWeight σ τ w r
    IntegrableOn cost W ∧ (∫ w in W, cost w) =
      ∫ x in rayMap σ τ '' capStrip W R, max 0 (-Gc c (jacobian u x)) := by
  intro cost
  let F := rayMap σ τ
  let g := fun x => max 0 (-Gc c (jacobian u x))
  let G := fun x => |(fderiv ℝ F x).det| • g (F x)
  have df : ∀ x ∈ capStrip W R, HasFDerivWithinAt F (fderiv ℝ F x) (capStrip W R) x := by
    intro x h
    obtain ⟨a,b⟩ := d _ h.1
    have e := (rayJac a.hasDerivAt b.hasDerivAt (x 1)).1
    rw [show pair (x 0) (x 1) = x by ext j;fin_cases j <;> rfl] at e
    exact e.hasFDerivAt.hasFDerivWithinAt
  have j : IntegrableOn G (capStrip W R) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume mt df inj g).mp ig
  have k := capFubini ms mt nn j
  have eq : cost = fun w => ∫ r in (0:ℝ)..R w, G (pair w r) := by
    funext w
    apply intervalIntegral.integral_congr
    intro r _
    exact mul_comm _ _
  rw [eq]
  exact ⟨k.1,k.2.trans (integral_image_eq_integral_abs_det_fderiv_smul volume mt df inj g).symm⟩

theorem debitEnvelope {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    {H I : Set Plane} {c ε : ℝ} (he : 0 < ε) (h : H ∩ cell ⊆ I)
    (ig : IntegrableOn (fun x => max 0 (-Gc c (jacobian u x))) I) :
    debit u c ε H ≤ (∫ x in I, max 0 (-Gc c (jacobian u x)))/ε := by
  have a : μ.restrict H ≤ volume.restrict I := by
    unfold μ
    rw [Measure.restrict_restrict' cellMeas]
    exact Measure.restrict_mono h le_rfl
  have ip : Integrable (fun x => max 0 (-Gc c (jacobian u x))) (μ.restrict H) :=
    Integrable.mono_measure ig a
  unfold debit
  apply div_le_div_of_nonneg_right _ he.le
  exact (integral_mono (gcInt c hu).neg.integrableOn ip (fun x => le_max_right _ _)).trans
    (integral_mono_measure a (Eventually.of_forall fun _ => le_max_left _ _) ig)
#print axioms capImage
#print axioms debitEnvelope

