import D8Directions
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem packedArea8 {S K : Set Plane} (hk : IsClosed K) (sub : S ⊆ cell)
    {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (N : ℕ)
    (cover : ∀ p ∈ S, ∃ I : Finset Plane, I.card ≤ N ∧ (∀ e ∈ I, ‖e‖ = 1) ∧
      ∀ x ∈ S, dist x p ≤ 2*d → ∃ e ∈ I, x ∈ clearStrip K e d s) :
    volume.real S ≤ (N*9*s/d)*volume.real (⋃ p ∈ S, closedBall p d) := by
  classical
  apply spatialSum8 sub hd (by positivity)
  intro p i
  obtain ⟨I,n,unit,cov⟩ := cover p i
  let F := fun e => clearStrip K e d s ∩ closedBall p (2*d)
  have a : S ∩ closedBall p (2*d) ⊆ ⋃ e ∈ I, F e := by
    intro x j
    obtain ⟨e,l,k⟩ := cov x j.1 (mem_closedBall.mp j.2)
    exact mem_iUnion₂.mpr ⟨e,l,k,j.2⟩
  have b : (⋃ e ∈ I, F e) ⊆ cell := by
    intro x j
    obtain ⟨e,l,k⟩ := mem_iUnion₂.mp j
    exact k.1.1.1
  refine ((measureReal_mono a ((measure_mono b).trans_lt compactCell.measure_lt_top).ne).trans
    (measureReal_biUnion_finset_le I F)).trans ?_
  have scale : volume.real (closedBall p (2*d+d)) = 9*volume.real (closedBall p d) := by
    rw [Measure.addHaar_real_closedBall' volume p (by positivity),
      Measure.addHaar_real_closedBall' volume p hd.le]
    simp only [Plane,finrank_euclideanSpace, Fintype.card_fin]
    ring
  calc
    _ ≤ ∑ _e ∈ I, volume.real (closedBall p (2*d+d)) / d * s :=
      Finset.sum_le_sum fun e j => localPacking8 hk (unit e j) hd hs p
    _ = (I.card*9*s/d)*volume.real (closedBall p d) := by
      rw [Finset.sum_const,nsmul_eq_mul,scale];ring
    _ ≤ _ := by gcongr
#print axioms packedArea8
