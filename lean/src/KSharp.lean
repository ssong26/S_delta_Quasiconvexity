import KLip
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Morrey

theorem inwardSharp {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s)) :
    let f := fun x => X (jacobian u x)
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ s ∈ S, ∀ x t : Plane, ‖t‖ = 1 →
      ∀ d > (0:ℝ), dist x s+d < δ → ∀ q : Plane,
      x-q = dist x q • t → u (x+d • t) ≠ u q → ∀ t₀ : Plane, ∀ ψ lam m : ℝ,
        0 < lam → 0 < m → m ≤ ‖fderiv ℝ f s‖ →
        ψ = -fderiv ℝ f s t₀ → lam*‖fderiv ℝ f s‖ ≤ ψ →
        supportH u (f x) (x+d • t) q x +
          (1-dist t t₀/lam-C*(dist x s+d)/(lam*m))*ψ*d^2/2 ≤
          slack u (f x) (x+d • t) q := by
  intro f
  obtain ⟨δ,hd,C,hC,h⟩ := uniformDerivativeLip k (fun s m => levelSmoothTwo hs (gap s m))
  refine ⟨δ,hd,C,hC,?_⟩
  intro s a x t ht d pd small q ray neq t₀ ψ lam m hl hm ml eq l
  apply inwardGrowth (hs.of_le (by simp)) pd ht ray neq
  intro r mr
  let z := fun y : ℝ => x+y • t
  have localD (y) (b : y ∈ Icc 0 r) : dist (z y) s ≤ dist x s+d := by
    have e : dist (z y) x = y := by
      unfold z;rw [dist_self_add_left,norm_smul,ht,mul_one,Real.norm_eq_abs,abs_of_nonneg b.1]
    linarith [dist_triangle (z y) x s,mr.2,b.2]
  have df (y) (b : y ∈ Icc 0 r) :
      HasDerivAt (f ∘ z) (fderiv ℝ f (z y) t) y := by
    have w : HasDerivAt z t y := by simpa only [one_smul] using ((hasDerivAt_id' y).smul_const t).const_add x
    exact (h s a _ ((localD y b).trans_lt small)).1.hasFDerivAt.comp_hasDerivAt _ w
  obtain ⟨y,b,g⟩ := exists_hasDerivAt_eq_slope (f ∘ z) (fun y => fderiv ℝ f (z y) t) mr.1
    (fun y m => (df y m).continuousAt.continuousWithinAt) (fun y m => df y (Ioo_subset_Icc_self m))
  have near := localD y (Ioo_subset_Icc_self b)
  have diff : dist (fderiv ℝ f (z y)) (fderiv ℝ f s) ≤ C*(dist x s+d) :=
    (h s a _ (near.trans_lt small)).2.trans (mul_le_mul_of_nonneg_left near hC.le)
  have j := (fderiv ℝ f (z y) - fderiv ℝ f s).le_opNorm t
  rw [sub_apply,Real.norm_eq_abs,ht,mul_one,← dist_eq_norm] at j
  have v := (fderiv ℝ f s).le_opNorm (t-t₀)
  rw [map_sub,Real.norm_eq_abs,← dist_eq_norm] at v
  have ang : ‖fderiv ℝ f s‖*dist t t₀ ≤ dist t t₀/lam*ψ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith [mul_le_mul_of_nonneg_left l (dist_nonneg (x := t) (y := t₀))]
  have err : C*(dist x s+d) ≤ C*(dist x s+d)/(lam*m)*ψ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hl hm)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ml hl.le).trans l) (by positivity)
  have u1 := (abs_le.mp j).2.trans diff
  have u2 := (abs_le.mp v).2.trans ang
  rw [sub_zero,eq_div_iff mr.1.ne',Function.comp_apply,Function.comp_apply,
    show z 0 = x by simp [z]] at g
  change _ ≤ f x - f (z r)
  conv_rhs => rw [← neg_sub,← g,← neg_mul]
  apply mul_le_mul_of_nonneg_right _ mr.1.le
  rw [sub_mul,sub_mul,one_mul]
  linarith
#print axioms inwardSharp

