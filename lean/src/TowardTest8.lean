import TowardLinear8
import AwayTest8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem towardTest8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} {c ε β M w D H G : ℝ} (hc : 0 < c) (he : ε < c)
    (hk : allowed u c K) (hm : 0 < M) (bd : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M)
    {z : Plane × Plane} (hz : z ∈ pairs8 u c ε β K)
    {y : Plane} (hy : y ∈ K) (dy : dist y z.1 ≤ H) (hd : 0 < D) (small : D ≤ H)
    (le : D < dist z.1 z.2)
    (grad : ‖fderiv ℝ (supportH u c z.1 z.2) z.1‖ ≤ G)
    (gap : ∀ r ∈ Ioo 0 D, let t := rayDir z.1 z.2; let b := rayDir (u z.1) (u z.2)
      ⟪b,fderiv ℝ u (z.1-r • t) t⟫ + ⟪b,fderiv ℝ u (z.1-(D-r) • t) t⟫ ≤ 2*c-w/2) :
    let Δ := dist y (z.1-D • rayDir z.1 z.2)
    w*D/4 ≤ ε*dist z.1 z.2 + (G+M*H)*Δ + c*(Δ^2/(2*(dist z.1 z.2-D))) := by
  intro Δ
  obtain ⟨n,v⟩ := pair8Nonzero he hz
  obtain ⟨a,b,d⟩ := shiftRay8 n le
  have drop := towardDrop8 hs n v hd le.le gap
  have l : dist (z.1-D • rayDir z.1 z.2) z.1 ≤ H := by
    rw [dist_self_sub_left,norm_smul,rayUnit n,mul_one,Real.norm_of_nonneg hd.le]
    exact small
  have t := sideShift8 hs hc hm n v b d l dy bd
  rw [a] at t
  have pos : 0 ≤ supportH u c z.1 z.2 y :=
    (show 0 ≤ slack u c y z.2 from sub_nonneg.mpr (by
      simpa only [Real.coe_toNNReal _ hc.le] using hk.2.2.dist_le_mul y hy z.2 hz.2.1)).trans
      (supportUpper _ _ _ _ _)
  have g := mul_le_mul_of_nonneg_right grad (show 0 ≤ Δ from dist_nonneg)
  unfold Δ at g ⊢
  linarith only [t,pos,g,drop,hz.2.2]
#print axioms towardTest8


