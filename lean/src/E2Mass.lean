import E2Series
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem alphaLe8 (u : Plane → Plane) (p : Plane) : alpha8 u p ≤ 1 := by
  let f := fun x => X (jacobian u x)
  have h : ‖topRay8 u p‖ ≤ 1 := by
    unfold topRay8
    split
    · next e => exact e.choose_spec.1.le
    · simp
  have j := (fderiv ℝ f p).le_opNorm (topRay8 u p)
  have y : ‖grad f p‖ = ‖fderiv ℝ f p‖ := by simp [grad]
  change |fderiv ℝ f p (topRay8 u p) / ‖grad f p‖| ≤ 1
  rw [abs_div,y,abs_of_nonneg (norm_nonneg _),← Real.norm_eq_abs]
  by_cases a : ‖fderiv ℝ f p‖ = 0
  · simp [a]
  rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm a)),one_mul]
  exact j.trans (mul_le_of_le_one_right (norm_nonneg _) h)

theorem massSum8 (P : ℕ → ℕ → Set (Plane × Plane)) (π : Plane → Plane)
    (side : Plane → Bool) (o : Bool) (p : Plane)
    (sm : Summable (fun ij : hits8 P π side o p => dy8 ij.val.2/dy8 ij.val.1)) :
    HasSum (fun ij : ℕ × ℕ =>
      {s | ij ∈ hits8 P π side o s}.indicator (fun _ => dy8 ij.2/dy8 ij.1) p)
      (mass8 P π side o p) := by
  classical
  let f := fun ij : ℕ × ℕ => dy8 ij.2/dy8 ij.1
  have h : Summable ((hits8 P π side o p).indicator f) := summable_subtype_iff_indicator.mp sm
  have eq : (fun ij : ℕ × ℕ =>
      {s | ij ∈ hits8 P π side o s}.indicator (fun _ => dy8 ij.2/dy8 ij.1) p) =
      (hits8 P π side o p).indicator f := by
    funext i
    by_cases a : i ∈ hits8 P π side o p <;> simp [a,f]
  rw [eq]
  have v : mass8 P π side o p = ∑' i, (hits8 P π side o p).indicator f i :=
    tsum_subtype _ f
  rw [v]
  exact h.hasSum

theorem ratioLe8 {u : Plane → Plane} {K : Set Plane} {c ε β γ C₀ Λ : ℝ}
    {α : Plane → ℝ} {near : Plane → Plane} {i j : ℕ} {z : Plane × Plane}
    (ec : ε < c) (m : z ∈ class8 u c ε β γ C₀ Λ K α near i j) :
    dy8 j/dy8 i ≤ 1 := by
  have a := (gapTilt8 ec z m.1).trans m.2.2.2.1.2
  have b := m.2.2.2.2.1.1
  have h : i ≤ j := by
    by_contra! l
    have w : dy8 i ≤ dy8 (j+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) l
    exact (b.trans_le (a.trans w)).false
  exact div_le_one_of_le₀ (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (by unfold dy8;positivity)
#print axioms alphaLe8
#print axioms massSum8
#print axioms ratioLe8
