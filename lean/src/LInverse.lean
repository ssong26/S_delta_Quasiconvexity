import LBoth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open Set Metric MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem rayInverse {σ τ : ℝ → Plane} {w : ℝ}
    (cs : ContDiffAt ℝ 1 σ w) (ct : ContDiffAt ℝ 1 τ w)
    (ha : 0 < rayAlpha σ τ w) :
    ∃ F : OpenPartialHomeomorph Plane Plane, (F : Plane → Plane) = rayMap σ τ ∧
      pair w 0 ∈ F.source ∧ σ w ∈ F.target ∧
      ∃ δ > (0:ℝ), ∀ z r : ℝ, dist z w < δ → |r| ≤ δ →
        pair z r ∈ F.source ∧ F.symm (σ z+r • τ z) = pair z r := by
  let x := pair w 0
  let f := rayMap σ τ
  have a : ContDiffAt ℝ 1 (fun y : Plane => y 0) x := by fun_prop
  have b : ContDiffAt ℝ 1 (fun y : Plane => y 1) x := by fun_prop
  have h : ContDiffAt ℝ 1 f x := (cs.comp x a).add (b.smul (ct.comp x a))
  obtain ⟨d,g⟩ := rayJac (cs.differentiableAt one_ne_zero).hasDerivAt
    (ct.differentiableAt one_ne_zero).hasDerivAt 0
  have n : (fderiv ℝ f x).det ≠ 0 := by
    rw [g,zero_mul,add_zero]
    exact abs_pos.mp ha
  let D := (LinearMap.equivOfDetNeZero (fderiv ℝ f x).toLinearMap n).toContinuousLinearEquiv
  have e : HasFDerivAt f (D : Plane →L[ℝ] Plane) x := d.hasFDerivAt
  let F := h.toOpenPartialHomeomorph f e one_ne_zero
  have s : x ∈ F.source := h.mem_toOpenPartialHomeomorph_source e one_ne_zero
  have j : σ w ∈ F.target := by
    have q : f x ∈ F.target := F.map_source s
    rw [show f x = σ w from show σ w + (0:ℝ) • τ w = σ w by simp] at q
    exact q
  have cp : Continuous (fun y : ℝ × ℝ => pair y.1 y.2) := by
    rw [show (fun y : ℝ × ℝ => pair y.1 y.2) =
      fun y : ℝ × ℝ => y.1 • e0 + y.2 • e1 by
        funext y;ext i;fin_cases i <;> simp [pair,e0,e1]]
    fun_prop
  obtain ⟨δ,hδ,v⟩ := Metric.mem_nhds_iff.mp ((cp.continuousAt (x := (w,0))).preimage_mem_nhds
    (F.open_source.mem_nhds s))
  refine ⟨F,rfl,s,j,δ/2,half_pos hδ,?_⟩
  intro z r l m
  have i : pair z r ∈ F.source := v (a := (z,r)) (by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    change dist z w < δ ∧ dist r 0 < δ
    rw [Real.dist_eq (x := r),sub_zero]
    constructor <;> linarith)
  exact ⟨i,F.left_inv i⟩
#print axioms rayInverse

