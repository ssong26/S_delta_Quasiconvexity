import E12
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey
theorem interiorLimit (d : ℝ) (hd : 0 < d)
    (inside : ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ → X A < 1 →
      0 ≤ ∫ x, S d (A + jacobian φ x) ∂μ)
    (A : Mat) (φ : Plane → Plane) {k : NNReal}
    (hl : LipschitzWith k φ) (hp : Periodic2 φ) (ha : X A ≤ 1) :
    0 ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  let t := fun n => 1-scaleRad n
  have nt (n) : 0 ≤ t n := by
    unfold t scaleRad
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))
  have lt (n) : t n < 1 := sub_lt_self _ (by unfold scaleRad;positivity)
  have lim : Tendsto t atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub radiusLimit
  have l (n) : LipschitzWith k (t n • φ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Pi.smul_apply,Pi.smul_apply,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (nt n)]
    exact (mul_le_of_le_one_left dist_nonneg (lt n).le).trans (hl.dist_le_mul x y)
  apply limitNonneg d hd A φ (fun n => t n • A) (fun n => t n • φ)
    (by simpa using lim.smul (tendsto_const_nhds (x := A))) l
  · filter_upwards [ae_restrict_of_ae (hl.ae_differentiableAt (μ := volume))] with x hx
    have e (n) : jacobian (t n • φ) x = t n • jacobian φ x := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jacobian,fderiv_const_smul hx]
    simp_rw [e]
    simpa using lim.smul (tendsto_const_nhds (x := jacobian φ x))
  · intro n
    apply inside _ _ (l n) (by intro x a;simp only [Pi.smul_apply,hp x a])
    apply lt_of_le_of_lt _ (lt n)
    apply (spectral _ _ (nt n)).mp
    intro z
    have e : action (t n • A) z = t n • action A z := by
      ext i; fin_cases i <;> simp [action,pair] <;> ring
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (nt n)]
    apply mul_le_mul_of_nonneg_left _ (nt n)
    simpa using (spectral A 1 zero_le_one).mpr ha z
#print axioms interiorLimit

