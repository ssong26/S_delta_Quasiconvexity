import KUniform
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Morrey

theorem levelSmoothTwo {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) {s : Plane}
    (gap : |Y (jacobian u s)| < X (jacobian u s)) :
    ContDiffAt ℝ 2 (fun x => X (jacobian u x)) s := by
  have h : ContDiff ℝ 2 (fderiv ℝ u) :=
    (contDiff_infty_iff_fderiv.mp hs).2.of_le (by simp)
  have a (i j : Fin 2) : ContDiffAt ℝ 2 (fun x => jacobian u x i j) s := by
    fin_cases i <;> fin_cases j <;> simp [jacobian] <;> fun_prop
  obtain ⟨l,r⟩ := abs_lt.mp gap
  unfold X Y at l r
  have p : 0 < P (jacobian u s) := by linarith
  have q : 0 < R (jacobian u s) := by linarith
  apply ContDiffAt.add
  · unfold P at *
    apply ContDiffAt.div_const
    apply ContDiffAt.sqrt
    · exact (((a 0 0).add (a 1 1)).pow 2).add (((a 1 0).sub (a 0 1)).pow 2)
    · intro e;rw [e,Real.sqrt_zero] at p;norm_num at p
  · unfold R at *
    apply ContDiffAt.div_const
    apply ContDiffAt.sqrt
    · exact (((a 0 0).sub (a 1 1)).pow 2).add (((a 1 0).add (a 0 1)).pow 2)
    · intro e;rw [e,Real.sqrt_zero] at q;norm_num at q


theorem uniformDerivativeLip {f : Plane → ℝ} {S : Set Plane} (k : IsCompact S)
    (smooth : ∀ s ∈ S, ContDiffAt ℝ 2 f s) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ s ∈ S, ∀ x : Plane, dist x s < δ →
      DifferentiableAt ℝ f x ∧ dist (fderiv ℝ f x) (fderiv ℝ f s) ≤ C*dist x s := by
  let P := fun T : Set Plane => ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ s ∈ T, ∀ x : Plane, dist x s < δ →
      DifferentiableAt ℝ f x ∧ dist (fderiv ℝ f x) (fderiv ℝ f s) ≤ C*dist x s
  apply k.induction_on (p := P)
  · exact ⟨1,one_pos,1,one_pos,by simp⟩
  · rintro t v sub ⟨d,a,C,b,h⟩
    exact ⟨d,a,C,b,fun s m => h s (sub m)⟩
  · rintro t v ⟨d,a,C,b,h⟩ ⟨d',a',C',b',h'⟩
    refine ⟨min d d',lt_min a a',max C C',b.trans_le (le_max_left _ _),?_⟩
    intro s m x hx
    rcases m with m|m
    · obtain ⟨g,l⟩ := h s m x (lt_min_iff.mp hx).1
      exact ⟨g,l.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
    · obtain ⟨g,l⟩ := h' s m x (lt_min_iff.mp hx).2
      exact ⟨g,l.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  intro z m
  have h := smooth z m
  have u : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (by norm_num)
  obtain ⟨C,T,a,l⟩ := u.exists_lipschitzOnWith
  obtain ⟨d,hd,b⟩ := Metric.eventually_nhds_iff.mp
    ((h.eventually (by simp)).and (show ∀ᶠ x in 𝓝 z, x ∈ T from a))
  refine ⟨ball z (d/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hd)),
    d/2,half_pos hd,C+1,by positivity,?_⟩
  intro s ms x hx
  have t := mem_ball.mp ms
  obtain ⟨j,q⟩ := b (y := x) (by linarith [dist_triangle x s z])
  exact ⟨j.differentiableAt (by norm_num),(l.dist_le_mul x q s (b (y := s) (by linarith)).2).trans
    (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩
#print axioms levelSmoothTwo
#print axioms uniformDerivativeLip
