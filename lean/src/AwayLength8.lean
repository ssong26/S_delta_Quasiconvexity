import AwayGap8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem awayLength8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} {c ε β : ℝ} (he : ε < c) {z : Plane × Plane}
    (hz : z ∈ pairs8 u c ε β K) {s e : Plane} {w δ M L : ℝ}
    (hM : 0 < M) (hw : 0 < w) (hp : 0 < dist z.1 s)
    (proj : z.1 = s + (-dist z.1 s) • e)
    (f : Plane → ℝ) (hf : ∀ x, f x = X (jacobian u x)) (hc : f s = c)
    (quad : ∀ x, dist x s < δ → ‖f x-f s-fderiv ℝ f s (x-s)‖ ≤ M*dist x s^2)
    (err : |c-f z.1-w*dist z.1 s| ≤ w*dist z.1 s/10)
    (thin : 4*ε < c-f z.1)
    (angle : ‖fderiv ℝ f s‖ * dist e (rayDir z.1 z.2) ≤ w/10)
    (hδ : dist z.1 s + L ≤ δ) (small : M*(dist z.1 s+L) ≤ w/10) :
    L < dist z.1 z.2 := by
  obtain ⟨r,⟨hr,hl⟩,gap⟩ := chordGap8 hs he hz
  by_contra! H
  rw [← hc] at err thin
  have v := awayGap8 hM hw hp hr.le proj (rayUnit (pair8Nonzero he hz).1)
    quad err angle (by linarith) (by nlinarith)
  unfold gap8 at gap
  rw [← hf,← hc] at gap
  linarith [(abs_le.mp err).2,mul_pos hw hr,mul_pos hw hp]
#print axioms awayLength8
