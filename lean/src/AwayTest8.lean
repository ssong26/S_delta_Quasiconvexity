import SideShift8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem shiftRay8 {p q : Plane} (n : p ≠ q) {D : ℝ} (le : D < dist p q) :
    let x := p-D • rayDir p q
    dist x q = dist p q-D ∧ x ≠ q ∧ rayDir x q = rayDir p q := by
  intro x
  have eq : x-q = (dist p q-D) • rayDir p q := by
    unfold x
    rw [sub_right_comm,sub_smul,rayScale]
  have h : dist x q = dist p q-D := by
    rw [dist_eq_norm,eq,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr le.le),rayUnit n,mul_one]
  refine ⟨h,dist_pos.mp (h.symm ▸ sub_pos.mpr le),?_⟩
  change (dist x q)⁻¹ • (x-q) = _
  rw [eq,h,inv_smul_smul₀ (sub_pos.mpr le).ne']
#print axioms shiftRay8

theorem awayTest8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} {c ε β M w D H G : ℝ} (hc : 0 < c) (he : ε < c)
    (hk : allowed u c K) (hm : 0 < M) (bd : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M)
    {z : Plane × Plane} (hz : z ∈ pairs8 u c ε β K)
    {y : Plane} (hy : y ∈ K) (dy : dist y z.1 ≤ H) (hd : 0 < D) (small : D ≤ H)
    (le : D < dist z.1 z.2)
    (grad : ‖fderiv ℝ (supportH u c z.1 z.2) z.1‖ ≤ G)
    (gap : ∀ r ∈ Ioo 0 D, w*r/2 ≤ gap8 u c (z.1-r • rayDir z.1 z.2)) :
    let Δ := dist y (z.1-D • rayDir z.1 z.2)
    w*D^2/4 ≤ ε*dist z.1 z.2 + (G+M*H)*Δ + c*(Δ^2/(2*(dist z.1 z.2-D))) := by
  intro Δ
  obtain ⟨n,v⟩ := pair8Nonzero he hz
  obtain ⟨a,b,d⟩ := shiftRay8 n le
  have drop := radialDrop8 hs n v hd le.le gap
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
#print axioms awayTest8
