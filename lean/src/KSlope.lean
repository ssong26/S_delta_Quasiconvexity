import KDepth
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Morrey

theorem levelSmooth {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) {s : Plane}
    (gap : |Y (jacobian u s)| < X (jacobian u s)) :
    ContDiffAt ℝ 1 (fun x => X (jacobian u x)) s := by
  have h : ContDiff ℝ 1 (fderiv ℝ u) :=
    (contDiff_infty_iff_fderiv.mp hs).2.of_le (by simp)
  have a (i j : Fin 2) : ContDiffAt ℝ 1 (fun x => jacobian u x i j) s := by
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

theorem levelGrowth {f : Plane → ℝ} {s : Plane} (hs : ContDiffAt ℝ 1 f s)
    {η : ℝ} (he : 0 < η) :
    ∃ δ > (0:ℝ), ∀ x : Plane, dist x s < δ → ∀ t : Plane, ‖t‖ = 1 →
      ∀ r ∈ Ioo (0:ℝ) δ, ∀ t₀ : Plane,
        (-fderiv ℝ f s t₀ - ‖fderiv ℝ f s‖*dist t t₀ - η)*r ≤ f x - f (x+r • t) := by
  obtain ⟨d,hd,k⟩ := Metric.eventually_nhds_iff.mp
    ((hs.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound he)
  refine ⟨d/2,half_pos hd,?_⟩
  intro x hx t ht r m a
  have e : dist (x+r • t) x = r := by
    rw [dist_self_add_left,norm_smul,ht,mul_one,Real.norm_eq_abs,abs_of_pos m.1]
  have h := k (y := (x+r • t,x)) (by
    rw [Prod.dist_eq];exact max_lt (by linarith [dist_triangle (x+r • t) x s,m.2]) (by linarith))
  change ‖f (x+r • t) - f x - fderiv ℝ f s (x+r • t-x)‖ ≤ η*‖x+r • t-x‖ at h
  rw [add_sub_cancel_left,norm_smul,ht,mul_one,map_smul,smul_eq_mul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos m.1] at h
  have g := (fderiv ℝ f s).le_opNorm (t-a)
  rw [map_sub,Real.norm_eq_abs,← dist_eq_norm] at g
  linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right ((le_abs_self _).trans g) m.1.le]
#print axioms levelSmooth
#print axioms levelGrowth
