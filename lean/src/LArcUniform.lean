import LArc
open Set Metric MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem arcUniform {S : Set ℝ} (k : IsCompact S) {ν : ℝ} (hn : 0 < ν)
    {ε : ENNReal} (he : 0 < ε) :
    ∃ P ⊆ S, IsCompact P ∧ volume (S \ P) < ε ∧
      ∃ δ > (0:ℝ), ∀ x ∈ P, ∀ y : ℝ, dist y x < δ →
        ∃ z ∈ S, dist y z ≤ ν*dist y x := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  let F := fun n : ℕ => ⋂ y : ℝ, {x : ℝ | d n ≤ dist y x ∨ infDist y S ≤ ν*dist y x}
  have closed (n) : IsClosed (F n) := by
    apply isClosed_iInter
    intro y
    exact (isClosed_le (continuous_const (y := d n)) (continuous_const.dist continuous_id)).union
      (isClosed_le (continuous_const (y := infDist y S)) (continuous_const.mul
        (continuous_const.dist continuous_id)))
  have mono : Antitone (fun n => (F n)ᶜ) := by
    intro n m l
    apply compl_subset_compl.mpr
    intro x h
    exact mem_iInter.mpr fun y => (mem_iInter.mp h y).imp_left
      (fun j => le_trans (show d m ≤ d n by unfold d;gcongr) j)
  let ρ := (volume : Measure ℝ).restrict S
  have finite : IsFiniteMeasure ρ := ⟨by simp [ρ,k.measure_lt_top]⟩
  have zero : ρ (⋂ n, (F n)ᶜ) = 0 := by
    rw [← compl_mem_ae_iff]
    change ∀ᵐ x ∂ρ, x ∉ ⋂ n, (F n)ᶜ
    filter_upwards [arcDensity S k.measurableSet hn] with x a
    obtain ⟨δ,hδ,j⟩ := a
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hδ
    intro h
    apply mem_iInter.mp h n
    exact mem_iInter.mpr fun y => or_iff_not_imp_left.mpr fun b =>
      j y (lt_trans (lt_of_not_ge b) hn')
  have t := tendsto_measure_iInter_atTop (μ := ρ)
    (fun n => (closed n).measurableSet.compl.nullMeasurableSet) mono ⟨0,measure_ne_top _ _⟩
  rw [zero] at t
  obtain ⟨n,u⟩ := (t.eventually (gt_mem_nhds he)).exists
  refine ⟨S ∩ F n,inter_subset_left,k.inter_right (closed n),?_,d n,by unfold d;positivity,?_⟩
  · change ρ (F n)ᶜ < ε at u
    unfold ρ at u
    rw [Measure.restrict_apply (closed n).measurableSet.compl] at u
    rwa [show S \ (S ∩ F n) = (F n)ᶜ ∩ S by ext; simp;tauto]
  intro x m y l
  obtain ⟨z,h,e⟩ := k.exists_infDist_eq_dist ⟨x,m.1⟩ y
  exact ⟨z,h,e.symm.trans_le ((mem_iInter.mp m.2 y).resolve_left l.not_ge)⟩
#print axioms arcUniform

