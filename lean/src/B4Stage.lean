import Hessian8
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem globalBend {u : Plane → Plane} {A : Mat} (hs : ContDiff ℝ ∞ u) (hp : AffPer A u) :
    ∃ M > (0:ℝ), ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M := by
  let f := fderiv ℝ u
  have j : ContDiff ℝ ∞ f := (contDiff_infty_iff_fderiv.mp hs).2
  obtain ⟨C,b⟩ := compactCell.exists_bound_of_continuousOn (j.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro x
  obtain ⟨n,m⟩ := repCell x
  have e : f ∘ (fun z => id z + shift n) = f := by
    funext z
    unfold f
    simp only [Function.comp_apply,id_eq,← endAction,jacPeriodic (hs.of_le (by simp)) hp]
  have h := ((j.differentiable (by simp)) (x+shift n)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (shift n))
  rw [e] at h
  have d : fderiv ℝ f x = fderiv ℝ f (x+shift n) := by simpa using h.fderiv
  change ‖fderiv ℝ f x‖ ≤ _
  rw [d]
  exact (b _ m).trans (le_max_right _ _)

theorem B4proof {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} {c ε β C : ℝ} (hc : 0 < c) (e : ε < c)
    (M : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C)
    (z : Plane × Plane) (m : z ∈ pairs8 u c ε β K)
    (x : Plane) (l : dist z.1 z.2/2 ≤ dist x z.2) (v : Plane) :
    fderiv ℝ (fderiv ℝ (supportH u c z.1 z.2)) x v v =
      c/dist x z.2*(‖v‖^2-⟪rayDir x z.2,v⟫^2) -
        ⟪rayDir (u z.1) (u z.2),bend u x v⟫ ∧
    ‖bend u x v‖ ≤ C*‖v‖^2 ∧ c/dist x z.2 ≤ 2*c/dist z.1 z.2 := by
  have d := dist_pos.mpr (pair8Nonzero e m).1
  have p := (half_pos d).trans_le l
  refine ⟨hessian8 hs c _ _ _ _ (dist_pos.mp p),?_,?_⟩
  · have j := (fderiv ℝ (fderiv ℝ u) x).le_opNorm v
    unfold bend
    rw [sq,← mul_assoc]
    exact ((fderiv ℝ (fderiv ℝ u) x v).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (j.trans (mul_le_mul_of_nonneg_right (M x) (norm_nonneg _))) (norm_nonneg _))
  · exact (div_le_div_iff₀ p d).mpr (by nlinarith)
#print axioms globalBend
#print axioms B4proof
