import D8Sum
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem directionNet8 (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ r > (0:ℝ), ∀ v : Plane, ∃ I : Finset Plane, I.card ≤ N ∧
      (∀ e ∈ I, ‖e‖ = 1) ∧ ∀ t : Plane, ‖t‖ = 1 → dist t v ≤ C*r →
      ∃ e ∈ I, dist e t ≤ η*r := by
  classical
  obtain ⟨U,_,fin,cov⟩ := (isCompact_closedBall (0:Plane) C).finite_cover_balls (half_pos hη)
  refine ⟨fin.toFinset.card,?_⟩
  intro r hr v
  let P := fun z t : Plane => ‖t‖ = 1 ∧ dist t (v+r • z) ≤ r*(η/2)
  let J := fin.toFinset.filter (fun z => ∃ t, P z t)
  have a : ∀ z ∈ J, ∃ t, P z t := fun _ i => (Finset.mem_filter.mp i).2
  choose! f b using a
  refine ⟨J.image f,Finset.card_image_le.trans (Finset.card_filter_le _ _),?_,?_⟩
  · intro e i
    obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp i
    exact (b z j).1
  intro t ht d
  have m : r⁻¹ • (t-v) ∈ closedBall (0:Plane) C := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← dist_eq_norm,inv_mul_eq_div,div_le_iff₀ hr]
    exact d
  obtain ⟨z,i,l⟩ := mem_iUnion₂.mp (cov m)
  have w : P z t := by
    refine ⟨ht,?_⟩
    have h := mul_le_mul_of_nonneg_left (mem_ball.mp l).le hr.le
    rw [dist_eq_norm,show r*‖r⁻¹ • (t-v)-z‖ = ‖r • (r⁻¹ • (t-v)-z)‖ by
      rw [norm_smul,Real.norm_of_nonneg hr.le],smul_sub,smul_inv_smul₀ hr.ne'] at h
    rw [dist_eq_norm,← sub_sub]
    simpa [Real.norm_eq_abs,abs_of_pos hr] using h
  have j : z ∈ J := Finset.mem_filter.mpr ⟨fin.mem_toFinset.mpr i,t,w⟩
  refine ⟨f z,Finset.mem_image_of_mem f j,?_⟩
  linarith [(b z j).2,w.2,dist_triangle_right (f z) t (v+r • z)]
#print axioms directionNet8
