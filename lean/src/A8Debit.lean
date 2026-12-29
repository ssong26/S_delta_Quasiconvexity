import A8Area
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
theorem layer8 {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    (hs : ContDiff ℝ ∞ u) {c B ε d : ℝ} (hc : 0 < c) (cb : c ≤ B)
    (he : 0 < ε) (hd : 0 ≤ d) {S : Set Plane} (s : S ⊆ cell)
    (reg : ∀ p ∈ S, X (jacobian u p) ≤ c) (gap : ∀ p ∈ S, gap8 u c p ≤ d) :
    debit u c ε S ≤ volume.real S*(2*B*d)/ε := by
  let T := {p | -Gc c (jacobian u p) ≤ 2*B*d}
  have co : Continuous (fun p => -Gc c (jacobian u p)) :=
    (gcC.comp (f := fun p => (c,jacobian u p))
      (continuous_const.prodMk (jacSmooth (hs.of_le (by simp))))).neg
  have mt : MeasurableSet T := measurableSet_le co.measurable measurable_const
  have sub : S ⊆ T := fun p m => (lossBound c _ (reg p m)).2.trans
    ((mul_le_mul_of_nonneg_left (gap p m) (by positivity : 0 ≤ 2*c)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hd))
  have b : ∀ᵐ p ∂μ.restrict S, -Gc c (jacobian u p) ≤ 2*B*d :=
    ae_restrict_of_ae_restrict_of_subset sub (ae_restrict_mem mt)
  have a := integral_mono_ae (gcInt c hu).neg.integrableOn (integrable_const (2*B*d)) b
  rw [setIntegral_const,smul_eq_mul] at a
  have j : μ.real S = volume.real S := by
    simp only [measureReal_def]
    rw [← Measure.restrict_apply_univ]
    unfold μ
    rw [Measure.restrict_restrict' cellMeas,inter_eq_left.mpr s,Measure.restrict_apply_univ]
  rw [j] at a
  exact div_le_div_of_nonneg_right a he.le

theorem highDebit8 {u : Plane → Plane} {A : Mat} {k : NNReal} (hu : LipschitzWith k u)
    (hs : ContDiff ℝ ∞ u) (ha : X A ≤ 1) (hp : AffPer A u)
    {a B γ : ℝ} (ha1 : 1 < a) (hab : a ≤ B) (hg : 0 < γ) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ Icc a B, ∀ K, allowed u c K →
      (∀ x ∈ K, X (jacobian u x) ≤ c) → ∀ ε β : ℝ, 0 < ε → ε < δ → 0 < β →
      ∀ H ⊆ drop8 u c ε β K, H ⊆ high8 u c ε β γ K → debit u c ε H ≤ C*β := by
  obtain ⟨C,hC,δ,hd,h⟩ := highArea8 hs ha hp ha1 hab hg
  have bp : 0 < B := by linarith
  refine ⟨C*2*B,by positivity,δ,hd,?_⟩
  intro c hc K hk reg ε β he l hb H s t
  have j : high8 u c ε β γ K ⊆ cell := by rintro p ⟨q,m,_⟩;exact m.1.2
  have v := (measureReal_mono (μ := volume) t ((measure_mono j).trans_lt compactCell.measure_lt_top).ne).trans
    (h c hc K hk reg ε β he l)
  refine (layer8 hu hs (show 0 < c by linarith [hc.1]) hc.2 he hb.le (t.trans j)
    (fun _ m => reg _ (s m).1.1.1) (fun p m => ?_)).trans ?_
  · have w : c-β < X (jacobian u p) := lt_of_not_ge (s m).1.2
    unfold gap8; linarith
  · exact (div_le_iff₀ he).mpr (by linarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ 2*B*β by positivity)])
#print axioms layer8
#print axioms highDebit8

