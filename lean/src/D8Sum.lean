import D8Net
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem spatialSum8 {S : Set Plane} (sub : S ⊆ cell) {d B : ℝ} (hd : 0 < d)
    (hb : 0 ≤ B) (loc : ∀ p ∈ S, volume.real (S ∩ closedBall p (2*d)) ≤
      B*volume.real (closedBall p d)) :
    volume.real S ≤ B*volume.real (⋃ p ∈ S, closedBall p d) := by
  classical
  obtain ⟨I,s,dis,cov⟩ := spatialNet8 sub hd
  let F := fun p => S ∩ closedBall p (2*d)
  have a : S ⊆ ⋃ p ∈ I, F p := by
    intro x i
    obtain ⟨p,j,l⟩ := mem_iUnion₂.mp (cov i)
    exact mem_iUnion₂.mpr ⟨p,j,i,l⟩
  have b : (⋃ p ∈ I, F p) ⊆ cell := by
    intro x i
    obtain ⟨p,j,l⟩ := mem_iUnion₂.mp i
    exact sub l.1
  have c : (⋃ p ∈ I, closedBall p d) ⊆ ⋃ p ∈ S, closedBall p d :=
    iUnion₂_mono' fun p i => ⟨p,s i,Subset.rfl⟩
  have t : (⋃ p ∈ S, closedBall p d) ⊆ closedBall (0:Plane) (2+d) := by
    intro x i
    obtain ⟨p,j,l⟩ := mem_iUnion₂.mp i
    have n : ‖p‖ ≤ 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),nsq]
      obtain ⟨a₁,b₁⟩ := sub j 0
      obtain ⟨a₂,b₂⟩ := sub j 1
      nlinarith
    rw [mem_closedBall]
    have y := dist_triangle x p 0
    rw [dist_zero_right p] at y
    linarith [mem_closedBall.mp l]
  refine ((measureReal_mono a ((measure_mono b).trans_lt compactCell.measure_lt_top).ne).trans
    (measureReal_biUnion_finset_le I F)).trans ?_
  refine (Finset.sum_le_sum (s := I) (fun p i => loc p (s i))).trans ?_
  rw [← Finset.mul_sum,← measureReal_biUnion_finset dis (fun _ _ => isClosed_closedBall.measurableSet)
    (fun p _ => (isCompact_closedBall p d).measure_lt_top.ne)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono c
    ((measure_mono t).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne) hb
#print axioms spatialSum8
