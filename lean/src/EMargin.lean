import EOpt
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey
variable {v : Plane → Plane} {A : Mat} {c : ℝ}
theorem farMargin (hv : Continuous v) (ha : X A ≤ 1) (hp : AffPer A v)
    (hc : 1 < c) : ∃ D > 0, ∀ x y, D ≤ dist x y →
      dist (v x) (v y) ≤ ((1+c)/2)*dist x y := by
  have cp : Continuous (perPart A v) := hv.sub (action A).continuous
  obtain ⟨C,hC⟩ := compactCell.exists_bound_of_continuousOn cp.continuousOn
  have bd (x) : dist (v x) (action A x) ≤ C := by
    obtain ⟨n,hn⟩ := repCell x
    rw [dist_eq_norm]
    change ‖perPart A v x‖ ≤ C
    rw [← partPer hp x n]
    exact hC _ hn
  refine ⟨max 1 (4*C/(c-1)),lt_max_of_lt_left one_pos,fun x y h => ?_⟩
  have l := (div_le_iff₀ (by linarith : 0 < c-1)).mp (le_trans (le_max_right _ _) h)
  have a : dist (action A x) (action A y) ≤ 1 * dist x y := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact (spectral _ 1 zero_le_one).mpr ha _
  linarith [bd x,bd y,dist_triangle (v x) (action A x) (v y),
    dist_triangle (action A x) (action A y) (v y),dist_comm (v y) (action A y)]

theorem strictMargin (hv : LipschitzWith c.toNNReal v) (ha : X A ≤ 1) (hp : AffPer A v)
    (hc : 1 < c) {x : Plane} (hd : DifferentiableAt ℝ v x) (hx : X (jacobian v x) < c) :
    ∃ a < c, ∀ y, dist (v x) (v y) ≤ a * dist x y := by
  let B := fderiv ℝ v x
  have eq (z : Plane) : action (jacobian v x) z = B z := by
    have e : z 0 • e0 + z 1 • e1 = z := by
      ext i;fin_cases i <;> simp [e0,e1,pair]
    conv => rhs;rw [← e]
    rw [map_add,map_smul,map_smul]
    ext i
    fin_cases i <;> simp [B,action,pair,jacobian] <;> ring
  let r := (c-X (jacobian v x))/2
  have hr : 0 < r := by unfold r;linarith
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO.mp hd.hasFDerivAt).bound hr)
  obtain ⟨D,hD,hfar⟩ := farMargin hv.continuous ha hp hc
  let t := min 1 (δ/D)
  have ht : 0 < t := lt_min one_pos (div_pos hδ hD)
  refine ⟨max ((1+c)/2) (c-r*t),max_lt (by linarith) (sub_lt_self _ (mul_pos hr ht)),fun y => ?_⟩
  rcases le_or_gt D (dist x y) with h|h
  · exact (hfar x y h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  obtain ⟨z,hz,hzy⟩ := exists_dist_eq x y (sub_nonneg.mpr (show t ≤ 1 from min_le_left _ _))
    ht.le (by ring)
  have hz' : dist z x < δ := by
    rw [dist_comm,hz]
    exact (mul_lt_mul_of_pos_left h ht).trans_le ((le_div_iff₀ hD).mp (min_le_right _ _))
  have e := H hz'
  have b := (spectral _ _ (Xnn (jacobian v x))).mpr le_rfl (z-x)
  rw [eq] at b
  have a := hv.dist_le_mul z y
  rw [Real.coe_toNNReal _ (by linarith),hzy] at a

  have j := norm_le_norm_sub_add (v z-v x) (B (z-x))
  have d : ‖z-x‖ = t * dist x y := by rw [← dist_eq_norm,dist_comm,hz]
  change ‖v z-v x-B (z-x)‖ ≤ r * ‖z-x‖ at e
  rw [d] at b e
  rw [← dist_eq_norm,dist_comm] at j
  unfold r at *
  linarith [dist_triangle (v x) (v z) (v y)]
#print axioms farMargin
#print axioms strictMargin

