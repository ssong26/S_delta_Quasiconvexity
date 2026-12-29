import EArea
import ELayer
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey
theorem nearSlope {u : Plane → Plane} {k : NNReal} {A : Mat} {c : ℝ}
    (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hs : ContDiff ℝ 1 u) (hc : 1 < c)
    (near : ∃ β > 0, ∃ r > 0, ∃ B : ℝ, ∃ δ > 0, ∀ y ∈ Icc (c-r) (c+r), ∀ K,
      allowed u y K → (∀ p ∈ K, X (jacobian u p) ≤ y) →
      ∀ ε : ℝ, 0 < ε → ε < δ →
      (∫ p in released u K y ε \ {p | X (jacobian u p) ≤ y-β}, -Gc y (jacobian u p) ∂μ) ≤ B*ε) :
    localA (rate u) c := by
  obtain ⟨β,hβ,r,hr,B,δ,hδ,h⟩ := near
  let s := min r ((c-1)/2)
  have sr : s ≤ r := min_le_left _ _
  have sp : 0 < s := lt_min hr (by linarith)
  have a : 1 < c-s := by linarith [show s ≤ (c-1)/2 from min_le_right _ _]
  obtain ⟨C,_,d,hd,b⟩ := theorem3 hs ha hp a (show c-s ≤ c+s by linarith) hβ
  apply layerSlope hu ha hp hs hc
  refine ⟨s,sp,2*(c+s)^2*C+B,min d δ,lt_min hd hδ,?_⟩
  intro y hy K hk m ε he l
  let U := released u K y ε
  let T := {p | X (jacobian u p) ≤ y-β}
  have j : Continuous (jacobian u) := by
    have e : jacobian u = jet 0 ∘ fderiv ℝ u := by
      funext x
      simp only [Function.comp_apply,jet,zero_add,jacobian]
    rw [e]
    exact (jetC 0).comp (hs.continuous_fderiv one_ne_zero)
  have mt : MeasurableSet T := (isClosed_le (Xc.comp j) continuous_const).measurableSet
  have mu : MeasurableSet U := hk.1.measurableSet.diff
    (trimAllowed hu.continuous hp hk.1 hk.2.1 (y-ε)).1.measurableSet
  have w : μ.real (U ∩ T) ≤ C*ε := by
    rw [measureReal_def,Measure.restrict_apply (mu.inter mt),inter_comm]
    exact b y hy K hk ε he (lt_min_iff.mp l).1
  have i : Integrable (fun p => -Gc y (jacobian u p)) μ := (gcInt y hu).neg
  have f : (∫ p in U ∩ T, -Gc y (jacobian u p) ∂μ) ≤ 2*(c+s)^2*(C*ε) := by
    calc
      _ ≤ ∫ _ in U ∩ T, 2*(c+s)^2 ∂μ := by
        apply setIntegral_mono_on i.integrableOn (integrable_const _).integrableOn (mu.inter mt)
        intro p h'
        have z := (lossBound y _ (m p h'.1.1)).2
        have yp : 0 ≤ y := by linarith [hy.1]
        nlinarith [mul_nonneg yp (Xnn (jacobian u p)),hy.2]
      _ ≤ _ := by
        rw [setIntegral_const,smul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left w (by positivity)
  have g := h y ⟨by linarith [hy.1],by linarith [hy.2]⟩ K hk m ε he (lt_min_iff.mp l).2
  change (∫ p in U \ T, -Gc y (jacobian u p) ∂μ) ≤ B*ε at g
  change (∫ p in U, -Gc y (jacobian u p) ∂μ) ≤ _
  rw [← integral_inter_add_sdiff mt i.integrableOn]
  linarith
#print axioms nearSlope
