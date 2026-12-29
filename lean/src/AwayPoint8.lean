import AwayBand8
import AwayTest8
import AwayProduct8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 2000000 in
theorem awayPoint8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} {c ε β M w d D N L : ℝ} (hc : 0 < c) (he : ε < c)
    (hk : allowed u c K) (hm : 0 < M) (bd : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M)
    {z : Plane × Plane} (hz : z ∈ pairs8 u c ε β K)
    {y : Plane} (hy : y ∈ K) (dy : dist y z.1 ≤ 2*d)
    (hd : 0 < d) (size : d/2 ≤ D) (small : D ≤ d)
    (le : 2*d ≤ L) (len : L < dist z.1 z.2)
    (hw : 0 < w) (hn : 1 ≤ N) (hM : 2*M ≤ N) (curv : c*w ≤ N*L)
    (eps : 64*(ε*dist z.1 z.2) ≤ w*d^2)
    (gap : ∀ r ∈ Ioo 0 L, w*r/2 ≤ gap8 u c (z.1-r • rayDir z.1 z.2))
    {g : ℝ} (low : 0 ≤ gap8 u c y) (h : gap8 u c y ≤ g)
    (fit : gap8 u c y ≤ 2*w*d)
    (pos : 0 ≤ tilt u c z.1 z.2)
    (grad : ‖fderiv ℝ (supportH u c z.1 z.2) z.1‖ ≤ N*Real.sqrt (tilt u c z.1 z.2))
    (ang : 256*N^2*(Real.sqrt g + Real.sqrt (tilt u c z.1 z.2)) ≤ w)
    (shift : dist y (z.1-D • rayDir z.1 z.2) ≤
      N*d*(Real.sqrt g+Real.sqrt (tilt u c z.1 z.2))) :
    gap8 u c y ^ 2 ≤ 4*(128*N^2)^2*g*tilt u c z.1 z.2 := by
  let b := Real.sqrt (tilt u c z.1 z.2)
  have np : 0 < N := by linarith
  have t := awayTest8 hs hc he hk hm bd hz hy dy (by linarith : 0 < D) (by linarith)
    (by linarith) grad (fun r hr => gap r ⟨hr.1,by linarith [hr.2]⟩)
  have co : c/(2*(dist z.1 z.2-D))*w ≤ N := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 2*(dist z.1 z.2-D))]
    nlinarith only [curv,mul_le_mul_of_nonneg_left (show L ≤ 2*(dist z.1 z.2-D) by linarith) np.le]
  have gr : N*b+M*(2*d) ≤ N*(b+d) := by nlinarith
  have v := awayAbsorb8 hw hd (Real.sqrt_nonneg g) (Real.sqrt_nonneg _) hn
    dist_nonneg size shift ang eps gr co (by
      rw [div_mul_eq_mul_div,mul_div_assoc c]
      exact t)
  have p := awayProduct8 (Real.sqrt_nonneg g) (Real.sqrt_nonneg (tilt u c z.1 z.2)) low
    (by nlinarith : 1 ≤ 128*N^2) (by rwa [Real.sq_sqrt (low.trans h)])
    (by linarith only [fit,v])
  rwa [Real.sq_sqrt (low.trans h),Real.sq_sqrt pos] at p
#print axioms awayPoint8
