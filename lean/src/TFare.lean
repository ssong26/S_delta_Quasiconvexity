import TExc
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c ξ : ℝ} {p q : Plane}

theorem mixedSlack (hu : ContDiff ℝ 1 u) (hc : 0 < c)
    (ne : p ≠ q) (eq : slack u c p q = 0) {t : ℝ} (ht : 0 < t) :
    ∃ δ > 0, ∀ x y, dist x p < δ → dist y q < δ →
      slack u c x q + slack u c p y - 2*t*dist x p ≤ slack u c x y := by
  have n : u p ≠ u q := by
    intro h
    unfold slack at eq
    rw [h,dist_self,sub_zero] at eq
    exact (mul_pos hc (dist_pos.mpr ne)).ne' eq
  let f := fun z : Plane × Plane => slack u c z.1 z.2
  have a : ContDiffAt ℝ 1 (Prod.fst : Plane × Plane → Plane) (p,q) := contDiffAt_fst
  have b : ContDiffAt ℝ 1 (Prod.snd : Plane × Plane → Plane) (p,q) := contDiffAt_snd
  have d : ContDiffAt ℝ 1 f (p,q) :=
    (contDiffAt_const.mul (a.dist ℝ b ne)).sub
      ((hu.contDiffAt.comp _ a).dist ℝ (hu.contDiffAt.comp _ b) n)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((d.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound ht)
  refine ⟨δ,hδ,fun x y hx hy => ?_⟩
  have w (z) (hz : dist z q < δ) := h (y := ((x,z),(p,z))) (by
    simp only [Prod.dist_eq,dist_self,max_lt_iff];exact ⟨⟨hx,hz⟩,hδ,hz⟩)
  have r := w q (by rwa [dist_self])
  have s := w y hy
  simp only [f,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left dist_nonneg,
    ← dist_eq_norm,Real.dist_eq,abs_le] at r s
  linarith

theorem far3eLocal (hu : ContDiff ℝ 1 u) (hc : 0 < c)
    (hξ : 0 < ξ) (mp : p ∈ K) (mq : q ∈ K)
    (ne : p ≠ q) (eq : slack u c p q = 0) {C : ℝ} (hC : 0 < C) :
    ∃ δ > 0, ∀ ε > 0, ∀ x ∈ cutA u K c ξ ε, ∀ y ∈ cutA u K c ξ ε,
      dist x p < δ → dist y q < δ → dist x p ≤ C*ε →
      ε*dist x y ≤ slack u c x y := by
  let t := ξ*dist p q/(2*C)
  have l := dist_pos.mpr ne
  have ht : 0 < t := by unfold t;positivity
  obtain ⟨δ,hδ,m⟩ := mixedSlack hu hc ne eq ht
  let f := fun z : Plane × Plane =>
    (1/2+ξ)*(dist z.1 q+dist p z.2) - dist z.1 z.2 - 2*t*C
  have cp : Continuous f := by unfold f;fun_prop
  have fp : 0 < f (p,q) := by
    have e : 2*t*C = ξ*dist p q := by unfold t;field_simp
    unfold f
    rw [e]
    nlinarith
  obtain ⟨r,hr,g⟩ := Metric.eventually_nhds_iff.mp ((cp.tendsto _).eventually (lt_mem_nhds fp))
  refine ⟨min δ r,lt_min hδ hr,fun ε he x hx y hy a b s => ?_⟩
  have w := g (y := (x,y)) (by rw [Prod.dist_eq]; exact max_lt (lt_min_iff.mp a).2 (lt_min_iff.mp b).2)
  have A := hx.2 q mq
  have B := hy.2 p mp
  rw [dist_comm y p,dist_comm (u y) (u p)] at B
  have v := m x y (lt_min_iff.mp a).1 (lt_min_iff.mp b).1
  unfold f at w
  unfold slack at *
  linarith [mul_pos he w,mul_le_mul_of_nonneg_left s ht.le]
#print axioms mixedSlack
#print axioms far3eLocal

