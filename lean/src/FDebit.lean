import FLines
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem debitCut {u : Plane → Plane} {k : NNReal} {K S : Set Plane} {c ε : ℝ}
    (hu : LipschitzWith k u) (hk : IsClosed K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (he : 0 < ε) (sub : S ⊆ K) (B : Set Plane) :
    debit u c ε S ≤ debit u c ε (S ∩ B) + debit u c ε (S \ B) := by
  have ig : Integrable (fun p => -Gc c (jacobian u p)) μ := (gcInt c hu).neg
  have nn : ∀ᵐ x ∂μ.restrict K, 0 ≤ -Gc c (jacobian u x) :=
    ae_restrict_of_forall_mem hk.measurableSet fun x m => (lossBound _ _ (reg x m)).1
  have a : μ.restrict S ≤ μ.restrict (S ∩ B) + μ.restrict (S \ B) := by
    simpa only [inter_union_sdiff] using Measure.restrict_union_le (μ := μ) (S ∩ B) (S \ B)
  unfold debit
  rw [← add_div,← integral_add_measure ig.integrableOn ig.integrableOn]
  apply div_le_div_of_nonneg_right _ he.le
  apply integral_mono_measure a _ (Integrable.add_measure ig.integrableOn ig.integrableOn)
  exact ae_add_measure_iff.mpr ⟨ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans sub) nn,
    ae_restrict_of_ae_restrict_of_subset (sdiff_subset.trans sub) nn⟩

theorem chargeBound {n : ℕ} {ν : Measure EndIndex} [IsFiniteMeasure ν] {I : Fin n → Set EndIndex}
    {E : Set EndIndex} {g : Fin n → ℝ}
    (mi : ∀ i, MeasurableSet (I i)) (d : Pairwise (Function.onFun Disjoint I))
    (sep : ∀ i, Disjoint (I i) E) (b : ∀ i, g i ≤ ν.real (I i)) :
    (∑ i, g i) + ν.real E ≤ ν.real univ := by
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)
  refine (add_le_add_left a _).trans ?_
  rw [← measureReal_iUnion_fintype d mi,add_comm,← measureReal_union
    (disjoint_iUnion_right.mpr (fun i => (sep i).symm)) (MeasurableSet.iUnion mi)]
  exact measureReal_mono (subset_univ _)
#print axioms debitCut
#print axioms chargeBound

