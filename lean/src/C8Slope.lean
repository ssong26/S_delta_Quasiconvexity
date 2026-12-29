import C8Direction
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem slopeShift8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {p q x e : Plane} {c C : ℝ} (hc : 0 < c) (n : p ≠ q) (a : x ≠ q)
    (v : u p ≠ u q) (he : ‖e‖ = 1)
    (M : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C) :
    fderiv ℝ (supportH u c p q) p e - c*dist e (rayDir x q)^2/2 - C*dist x p ≤
      fderiv ℝ (supportH u c p q) x e := by
  let F := fderiv ℝ u
  have j : ContDiff ℝ ∞ F := (contDiff_infty_iff_fderiv.mp hs).2
  have b : ‖F x-F p‖ ≤ C*dist x p := by
    rw [dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => j.differentiable (by simp) y) (fun y _ => M y) (mem_univ _) (mem_univ _)
  have l := real_inner_le_norm (rayDir (u p) (u q)) ((F x-F p) e)
  rw [rayUnit v,one_mul] at l
  have h : _ ≤ C*dist x p := l.trans (((F x-F p).le_opNorm e).trans (by rw [he,mul_one];exact b))
  rw [ContinuousLinearMap.sub_apply,inner_sub_right] at h
  unfold F at h
  rw [support8Deriv hs c n,support8Deriv hs c a,(turnBounds (rayUnit a) he).1,
    (turnBounds (rayUnit n) he).1]
  linarith only [h,mul_nonneg hc.le (sq_nonneg (dist e (rayDir p q)))]

theorem C8slope {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {p q x e : Plane} {c C η G : ℝ} (hc : 0 < c) (cp : 0 < C) (cc : c ≤ C)
    (n : p ≠ q) (v : u p ≠ u q) (he : ‖e‖ = 1)
    (M : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C)
    (g : 0 < G) (g₁ : G ≤ 1) (hη : 0 < η)
    (small : 2*C*η < 1) (small' : 2*C*η+C*((1+4*C)*η)^2/2 ≤ 1/4)
    (l : Real.sqrt G ≤ 2*C*dist p q)
    (a : dist e (rayDir p q) ≤ η*Real.sqrt G) (d : dist x p ≤ η*G)
    (t : G/2 ≤ tilt u c p q)
    (b : ‖fderiv ℝ (supportH u c p q) p‖ ≤ C*Real.sqrt G) :
    x ≠ q ∧ G/4 ≤ fderiv ℝ (supportH u c p q) x e := by
  obtain ⟨y,j⟩ := arcTurn8 n cp g g₁ hη small l a d
  let H := fderiv ℝ (supportH u c p q) p
  have k : H (rayDir p q) = tilt u c p q := by
    unfold H;rw [support8Deriv hs c n,real_inner_self_eq_norm_sq,rayUnit n,one_pow,mul_one];rfl
  have m := H.le_opNorm (e-rayDir p q)
  rw [map_sub,k,Real.norm_eq_abs,← dist_eq_norm] at m
  have r := m.trans (mul_le_mul b a dist_nonneg (by positivity))
  rw [show C*Real.sqrt G*(η*Real.sqrt G) = C*η*G by
    rw [← Real.sq_sqrt g.le] <;> simp [Real.sqrt_sq (Real.sqrt_nonneg G)] <;> ring] at r
  have w := mul_le_mul cc (pow_le_pow_left₀ dist_nonneg j 2) (sq_nonneg _) cp.le
  rw [mul_pow,Real.sq_sqrt g.le] at w
  have s := slopeShift8 hs hc n y v he M
  unfold H at r
  exact ⟨y,by linarith only [s,t,(abs_le.mp r).1,w,mul_le_mul_of_nonneg_left d cp.le,
    mul_le_mul_of_nonneg_right small' g.le]⟩
#print axioms slopeShift8
#print axioms C8slope

