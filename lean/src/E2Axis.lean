import E2Normal
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey
theorem slopeAxis8 {f : Plane → ℝ} {p : Plane} (s : ContDiffAt ℝ 2 f p)
    (n : 0 < ‖fderiv ℝ f p‖) :
    ∃ i : Fin 2, ContDiffAt ℝ 2 (levelMap f i) p ∧ (fderiv ℝ (levelMap f i) p).det ≠ 0 ∧
      ∀ v : Plane, v i = 1 → fderiv ℝ f p v = 0 → ‖v‖ < 2 := by
  have h (i) : ContDiffAt ℝ 2 (levelMap f i) p :=
    (show ContDiffAt ℝ 2 (fun x : Plane => x i) p by fun_prop).smul contDiffAt_const |>.add
      (s.smul contDiffAt_const)
  have col (i : Fin 2) (v : Plane) : fderiv ℝ (levelMap f i) p v =
      v i • e0 + fderiv ℝ f p v • e1 := by
    have a : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
    have b : HasDerivAt (fun t : ℝ => (p+t • v) i) (v i) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (v i)).const_add (p i)
    have d := (s.differentiableAt (by norm_num)).hasFDerivAt
    have g := ((h i).differentiableAt (by norm_num)).hasFDerivAt
    rw [show p = p+(0:ℝ) • v by simp] at d g
    have j := (g.comp_hasDerivAt (l := levelMap f i) 0 a).unique ((b.smul_const e0).add
      ((d.comp_hasDerivAt (l := f) 0 a).smul_const e1))
    simpa using j
  let L := fderiv ℝ f p
  have eq (v : Plane) : L v = v 0*(L e0)+v 1*(L e1) := by
    conv_lhs => rw [show v = v 0 • e0 + v 1 • e1 by ext i;fin_cases i <;> simp [e0,e1,pair]]
    rw [map_add,map_smul,map_smul];rfl
  have nz : L e0 ≠ 0 ∨ L e1 ≠ 0 := by
    by_contra! w
    apply norm_pos_iff.mp n
    ext v
    change L v = 0
    rw [eq,w.1,w.2];ring
  rcases le_total |L e0| |L e1| with a|a
  · have b : L e1 ≠ 0 := by
      intro j
      rw [j,abs_zero] at a
      exact nz.elim (fun k => (abs_pos.mpr k).not_ge a) (fun k => k j)
    refine ⟨0,h 0,by rw [opArea,col,col];simp [areaSign,e0,e1,pair];exact b,?_⟩
    intro v j l
    change L v = 0 at l
    rw [eq,j,one_mul] at l
    have z : |v 1| ≤ 1 := by
      apply le_of_mul_le_mul_right _ (abs_pos.mpr b)
      rw [← abs_mul,one_mul,eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans l),abs_neg];exact a
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num),nsq,j]
    nlinarith [sq_abs (v 1),abs_nonneg (v 1)]
  · have b : L e0 ≠ 0 := by
      intro j
      rw [j,abs_zero] at a
      exact nz.elim (fun k => k j) (fun k => (abs_pos.mpr k).not_ge a)
    refine ⟨1,h 1,by rw [opArea,col,col];simp [areaSign,e0,e1,pair];exact b,?_⟩
    intro v j l
    change L v = 0 at l
    rw [eq,j,one_mul] at l
    have z : |v 0| ≤ 1 := by
      apply le_of_mul_le_mul_right _ (abs_pos.mpr b)
      rw [← abs_mul,one_mul,eq_neg_of_add_eq_zero_left l,abs_neg];exact a
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num),nsq,j]
    nlinarith [sq_abs (v 0),abs_nonneg (v 0)]
#print axioms slopeAxis8
