import KSharp
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
theorem uniformDerivativeLipE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E} {S : Set Plane} (k : IsCompact S)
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

theorem quadraticError {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {S : Set Plane} (k : IsCompact S)
    (smooth : ∀ s ∈ S, ContDiffAt ℝ 2 f s) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ s ∈ S, ∀ x : Plane, dist x s < δ →
      ‖f x-f s-fderiv ℝ f s (x-s)‖ ≤ C*dist x s^2 := by
  obtain ⟨δ,hd,C,hC,g⟩ := uniformDerivativeLipE k smooth
  refine ⟨δ,hd,C,hC,?_⟩
  intro s m x d
  let z := fun r : ℝ => s + r • (x-s)
  let F := fun r => f (z r) - r • fderiv ℝ f s (x-s)
  let D := fun r => (fderiv ℝ f (z r)-fderiv ℝ f s) (x-s)
  have l (r) (v : r ∈ Icc (0:ℝ) 1) : dist (z r) s ≤ dist x s := by
    unfold z
    rw [dist_self_add_left,norm_smul,← dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg v.1]
    exact mul_le_of_le_one_left dist_nonneg v.2
  have df (r) (v : r ∈ Icc (0:ℝ) 1) : HasDerivWithinAt F (D r) (Icc (0:ℝ) 1) r := by
    have dz : HasDerivAt z (x-s) r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (x-s)).const_add s
    have h := (g s m (z r) ((l r v).trans_lt d)).1.hasFDerivAt.comp_hasDerivAt r dz
    have e := (h.sub ((hasDerivAt_id' r).smul_const (fderiv ℝ f s (x-s)))).hasDerivWithinAt (s := Icc 0 1)
    rw [one_smul] at e
    exact e
  have b (r) (v : r ∈ Ico (0:ℝ) 1) : ‖D r‖ ≤ C*dist x s^2 := by
    have e := l r (Ico_subset_Icc_self v)
    have h := (g s m _ (e.trans_lt d)).2
    refine ((fderiv ℝ f (z r)-fderiv ℝ f s).le_opNorm (x-s)).trans ?_
    rw [← dist_eq_norm,← dist_eq_norm,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left e hC.le)) dist_nonneg
  have t := norm_image_sub_le_of_norm_deriv_le_segment_01' df b
  simp only [F,z,zero_smul,one_smul,add_zero,add_sub_cancel,sub_zero] at t
  rw [sub_right_comm]
  exact t

theorem distQuadratic (s q x : Plane) (n : s ≠ q) :
    dist x q ≤ dist s q + ⟪rayDir s q,x-s⟫ + dist x s^2 / (2*dist s q) := by
  have p := dist_pos.mpr n
  have h : dist x q^2 = dist s q^2 + dist x s^2 + 2*dist s q*⟪rayDir s q,x-s⟫ := by
    rw [mul_assoc,← real_inner_smul_left,rayScale,dist_eq_norm,
      show x-q = s-q+(x-s) by abel,norm_add_sq_real,← dist_eq_norm,← dist_eq_norm]
    ring
  rw [add_comm (dist s q + _),← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (dist x q-dist s q)]
#print axioms uniformDerivativeLipE
#print axioms quadraticError
#print axioms distQuadratic

