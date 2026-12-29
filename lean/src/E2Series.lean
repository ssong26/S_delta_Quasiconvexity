import E2Price
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem debitUnion8 {ι : Type} [Countable ι] {u : Plane → Plane} {k : NNReal}
    (hu : LipschitzWith k u) {c ε D : ℝ} (he : 0 < ε) (hd : 0 ≤ D)
    {K H : Set Plane} (hk : IsClosed K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (sub : H ⊆ K) (S : ι → Set Plane) (s : ∀ i, S i ⊆ K)
    (cov : H ⊆ ⋃ i, S i) {ν : Measure Plane} {w : Plane → ℝ}
    (f : ι → Plane → ℝ) (mf : ∀ i, Measurable (f i))
    (ig : ∀ i, Integrable (f i) ν) (nn : ∀ i p, 0 ≤ f i p)
    (sum : ∀ p, HasSum (fun i => f i p) (w p)) (int : Integrable w ν)
    (cost : ∀ i, debit u c ε (S i) ≤ D * ∫ p, f i p ∂ν) :
    debit u c ε H ≤ D * ∫ p, w p ∂ν := by
  let g := fun p => -Gc c (jacobian u p)
  have pos : 0 ≤ᵐ[μ.restrict K] g := ae_restrict_of_forall_mem hk.measurableSet
    fun p j => (lossBound _ _ (reg p j)).1
  have eq {A : Set Plane} (h : A ⊆ K) :
      ENNReal.ofReal (∫ p in A, g p ∂μ) = ∫⁻ p in A, ENNReal.ofReal (g p) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (gcInt c hu).neg.integrableOn
      (ae_restrict_of_ae_restrict_of_subset h pos)
  have wp (p) : 0 ≤ w p := (sum p).nonneg (fun i => nn i p)
  have y : ENNReal.ofReal (∫ p, w p ∂ν) =
      ∑' i, ENNReal.ofReal (∫ p, f i p ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ wp)]
    have t (p) : ENNReal.ofReal (w p) = ∑' i, ENNReal.ofReal (f i p) := by
      rw [← (sum p).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun i => nn i p) (sum p).summable
    simp_rw [t]
    rw [lintegral_tsum (fun i => (mf i).ennreal_ofReal.aemeasurable)]
    exact tsum_congr fun i => (ofReal_integral_eq_lintegral_ofReal
      (ig i) (ae_of_all _ (nn i))).symm
  unfold debit
  rw [div_le_iff₀ he,mul_right_comm]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hd he.le) (integral_nonneg wp))).mp
  rw [ENNReal.ofReal_mul (mul_nonneg hd he.le),y,← ENNReal.tsum_mul_left]
  change ENNReal.ofReal (∫ p in H, g p ∂μ) ≤ _
  rw [eq sub]
  refine ((lintegral_mono_set cov).trans (lintegral_iUnion_le S _)).trans (tsum_le_tsum fun i => ?_)
  rw [← eq (s i),← ENNReal.ofReal_mul (mul_nonneg hd he.le),mul_right_comm D ε]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ he).mp (cost i))
#print axioms debitUnion8
