import Eight
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem bothEndsLength (u : Plane → Plane) (K : Set Plane) (c : ℝ) (z : EndIndex) :
    ‖(bothEnds (lineMark u K c) z).2‖ =
      dist (tilePair u K c z).1 (tilePair u K c z).2 ∧
    ‖(bothEnds (lineMark u K c) z).2‖ =
      dist (endsAt u K c z.1 z.2.1).1 (endsAt u K c z.1 z.2.1).2 := by
  constructor
  · rw [tileMark,dist_eq_norm];rfl
  · unfold bothEnds lineMark
    split <;> simp [opposite,mark,dist_eq_norm]
    exact norm_sub_rev _ _

theorem tiny8 {κ t : ℝ} (h : 0 < κ) (ht : 0 < t) (A : ℝ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), A*x^κ < t := by
  have j : Continuous (fun x : ℝ => A*x^κ) :=
    continuous_const.mul (continuous_id'.rpow_const fun _ => Or.inr h.le)
  exact ((j.continuousAt (x := 0)).eventually (gt_mem_nhds (by
    simp only [Real.zero_rpow h.ne',mul_zero]; exact ht))).filter_mono nhdsWithin_le_nhds

#print axioms bothEndsLength
#print axioms tiny8

