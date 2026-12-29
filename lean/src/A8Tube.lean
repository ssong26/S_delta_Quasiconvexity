import A8Box
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey

theorem tube8 {S E : Set Plane} {π : Plane → Plane} {D : ℝ} (hD : 0 < D)
    (sub : MapsTo π S E) (close : ∀ p ∈ S, dist p (π p) ≤ D)
    (normal : ∀ y ∈ S, ∃ e : Facing, ∀ x ∈ S, dist (π x) (π y) ≤ D →
      |crossCoord e x-crossCoord e (π y)| ≤ 2*dist (π x) (π y)) :
    volume S ≤ μH[1] E * ENNReal.ofReal (16*D) := by
  have n : ENNReal.ofReal (16*D) ≠ 0 := by positivity
  rw [← ENNReal.div_le_iff n ENNReal.ofReal_ne_top,Measure.hausdorffMeasure_apply]
  refine le_iSup_of_le (ENNReal.ofReal D) (le_iSup_of_le (ENNReal.ofReal_pos.mpr hD) ?_)
  refine le_iInf fun T => le_iInf fun cov => le_iInf fun bd => ?_
  rw [ENNReal.div_le_iff n ENNReal.ofReal_ne_top,← ENNReal.tsum_mul_right]
  have j : S ⊆ ⋃ i, S ∩ π ⁻¹' T i := by
    intro x h
    obtain ⟨i,m⟩ := mem_iUnion.mp (cov (sub h))
    exact mem_iUnion.mpr ⟨i,h,m⟩
  refine (measure_mono j).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun i => ?_))
  rcases (S ∩ π ⁻¹' T i).eq_empty_or_nonempty with l|⟨y,hy⟩
  · rw [l,measure_empty];exact zero_le
  have a : ediam (T i) ≠ ⊤ := ((bd i).trans_lt ENNReal.ofReal_lt_top).ne
  have d : diam (T i) ≤ D := ENNReal.toReal_le_of_le_ofReal hD.le (bd i)
  obtain ⟨e,g⟩ := normal y hy.1
  refine (box8 (π y) e (diam_nonneg (s := T i)) hD.le ?_).trans ?_
  · intro x hx
    have w := dist_le_diam_of_mem' a (show π x ∈ T i from hx.2) (show π y ∈ T i from hy.2)
    exact ⟨(g x hx.1 (w.trans d)).trans (by linarith),
      by linarith [dist_triangle x (π x) (π y),close x hx.1]⟩
  · apply mul_le_mul_of_nonneg_right _ zero_le
    rw [diam,ENNReal.ofReal_toReal a]
    exact le_iSup_of_le (show (T i).Nonempty from ⟨π y,hy.2⟩) (by simp)
#print axioms tube8

