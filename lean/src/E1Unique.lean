import E1Point
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem strictFoot8 {f : Plane → ℝ} {T : Set Plane} (k : IsCompact T)
    (smooth : ∀ s ∈ T, ContDiffAt ℝ 2 f s) {m : ℝ} (hm : 0 < m)
    (reg : ∀ s ∈ T, m ≤ ‖fderiv ℝ f s‖) :
    ∃ δ > (0:ℝ), ∀ s ∈ T, ∀ p : Plane, dist p s < δ →
      (∀ z, f z = f s → dist p s ≤ dist p z) →
      ∀ y, f y = f s → dist p y ≤ dist p s → y = s := by
  obtain ⟨d,hd,K,hK,q⟩ := quadraticError k smooth
  refine ⟨min (d/2) (m/(2*K)),by positivity,?_⟩
  intro s i p h cl y e l
  obtain ⟨a,b⟩ := lt_min_iff.mp h
  have j : dist y s < d := by linarith [dist_triangle_left y s p]
  have w := q s i y j
  rw [e,sub_self,zero_sub,norm_neg,Real.norm_eq_abs] at w
  have n := hm.trans_le (reg s i)
  have v := closestNormal8 (smooth s i) n cl
  have gp : 0 < ‖grad f s‖ := by simpa [grad] using n
  have u : ‖levelNormal f s‖ = 1 := by
    rw [levelNormal,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ gp.ne']
  have r : areaSign 0 (levelNormal f s) (p-s) = 0 := by
    simp [levelNormal,areaSign] at v ⊢
    linear_combination ‖grad f s‖⁻¹ * v
  have x : |⟪levelNormal f s,y-s⟫| ≤ K*dist y s^2/m := by
    rw [levelNormal,real_inner_smul_left,ev,der,abs_mul,abs_of_pos (by positivity),
      ← div_eq_inv_mul]
    exact div_le_div₀ (by positivity) w hm (by simpa [grad] using reg s i)
  have z := abs_real_inner_le_norm (levelNormal f s) (p-s)
  rw [u,one_mul,← dist_eq_norm] at z
  have upper : ⟪p-s,y-s⟫ ≤ dist p s*(K*dist y s^2/m) := by
    rw [frameDot u,r,zero_mul,add_zero]
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul z x (abs_nonneg _) dist_nonneg)
  have eq := norm_sub_sq_real (p-s) (y-s)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm] at eq
  have lower : dist y s^2 ≤ 2*⟪p-s,y-s⟫ := by nlinarith [dist_nonneg (x := p) (y := y)]
  by_contra ne
  have pos := sq_pos_of_pos (dist_pos.mpr ne)
  have sm := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp b
  rw [← mul_div_assoc,le_div_iff₀ hm] at upper
  linarith [mul_lt_mul_of_pos_right sm pos,mul_le_mul_of_nonneg_right lower hm.le]
#print axioms strictFoot8
