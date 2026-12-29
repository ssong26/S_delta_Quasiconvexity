import JGrid
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

def bend (u : Plane → Plane) (x w : Plane) :=
  fderiv ℝ (fderiv ℝ u) x w w

def outSlope (u : Plane → Plane) (c : ℝ) (x q w : Plane) :=
  ⟪u x-u q,fderiv ℝ u x w⟫ - c^2 * ⟪x-q,w⟫
def outCurv (u : Plane → Plane) (c : ℝ) (x q w : Plane) :=
  ⟪u x-u q,bend u x w⟫ + ‖fderiv ℝ u x w‖^2 - c^2 * ‖w‖^2

theorem outDeriv {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) (c : ℝ) (s q w : Plane) (r : ℝ) :
    let x := fun a : ℝ => s + a • w
    HasDerivAt (fun a => -deficit u c (x a) q) (2*outSlope u c (x r) q w) r ∧
    HasDerivAt (fun a => outSlope u c (x a) q w) (outCurv u c (x r) q w) r := by
  intro x
  obtain ⟨du,h⟩ := contDiff_infty_iff_fderiv.mp hs
  have dx : HasDerivAt x w r := by simpa only [one_smul] using ((hasDerivAt_id' r).smul_const w).const_add s
  have dy := ((du _).hasFDerivAt.comp_hasDerivAt r dx).sub_const (u q)
  have dz := dx.sub_const q
  have dg := (((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r dx).clm_apply
    (hasDerivAt_const r w))
  constructor
  · have k := (dy.inner ℝ dy).sub ((dz.inner ℝ dz).const_mul (c^2))
    simp only [Function.comp_apply,real_inner_self_eq_norm_sq] at k
    unfold deficit outSlope
    simp only [dist_eq_norm,neg_sub]
    convert k using 1
    rw [real_inner_comm (fderiv ℝ u (x r) w),real_inner_comm w];ring
  · have k := (dy.inner ℝ dg).sub ((dz.inner ℝ (hasDerivAt_const r w)).const_mul (c^2))
    simp only [Function.comp_apply,map_zero,inner_zero_right,
      add_zero,zero_add,real_inner_self_eq_norm_sq] at k
    exact k

theorem strictlyAbove {d : ℝ} (hd : 0 < d) (f g h : ℝ → ℝ)
    (f0 : f 0 = 0) (g0 : g 0 = 0)
    (df : ∀ r, HasDerivAt f (2*g r) r) (dg : ∀ r, HasDerivAt g (h r) r)
    (pos : ∀ r ∈ Ioo 0 d, 0 < h r) : 0 < f d := by
  obtain ⟨z,m,e⟩ := exists_hasDerivAt_eq_slope f (fun x => 2*g x) hd
    (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => df x)
  obtain ⟨y,n,l⟩ := exists_hasDerivAt_eq_slope g h m.1
    (fun x _ => (dg x).continuousAt.continuousWithinAt) (fun x _ => dg x)
  have p := pos y ⟨n.1,n.2.trans m.2⟩
  rw [g0,sub_zero,sub_zero,eq_div_iff m.1.ne'] at l
  rw [f0,sub_zero,sub_zero,eq_div_iff hd.ne',← l] at e
  rw [← e]
  exact mul_pos (mul_pos (by norm_num) (mul_pos p m.1)) hd

#print axioms outDeriv
#print axioms strictlyAbove


theorem saturatedAdjoint {B : Op} {t : Plane} {c : ℝ}
    (hc : 0 < c) (op : ‖B‖ ≤ c) (ht : ‖t‖ = 1) (sat : ‖B t‖ = c) (w : Plane) :
    ⟪B t,B w⟫ = c^2 * ⟪t,w⟫ := by
  let x := fun r : ℝ => t + r • w
  let g := fun r : ℝ => ⟪B (x r),B (x r)⟫ - c^2*⟪x r,x r⟫
  have dx : HasDerivAt x w 0 := by simpa only [one_smul] using
    ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add t
  have dy := B.hasFDerivAt.comp_hasDerivAt 0 dx
  have d := (dy.inner ℝ dy).sub ((dx.inner ℝ dx).const_mul (c^2))
  have m : IsLocalMax g 0 := by
    apply Eventually.of_forall
    intro r
    change g r ≤ g 0
    simp only [g,real_inner_self_eq_norm_sq,show x 0 = t by simp [x],ht,sat,one_pow,mul_one,sub_self]
    apply sub_nonpos.mpr
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right op (norm_nonneg _))) _
  have z := m.hasDerivAt_eq_zero d
  simp only [Function.comp_apply,show x 0 = t by simp [x],real_inner_comm (B w),real_inner_comm w] at z
  rw [real_inner_comm (B w) (B t),real_inner_comm w t]
  linarith

theorem outInitial {u : Plane → Plane} {s q : Plane} {c : ℝ}
    (hc : 0 < c) (reg : X (jacobian u s) ≤ c) (n : s ≠ q) (tight : slack u c s q = 0)
    (sat : fderiv ℝ u s (rayDir s q) = c • rayDir (u s) (u q)) (w : Plane) :
    outSlope u c s q w = 0 := by
  have l := sub_eq_zero.mp tight
  have neq := dist_pos.mp ((mul_pos hc (dist_pos.mpr n)).trans_eq l)
  have a : ‖fderiv ℝ u s (rayDir s q)‖ = c := by
    rw [sat,norm_smul,rayUnit neq,Real.norm_eq_abs,abs_of_pos hc,mul_one]
  have b := saturatedAdjoint hc ((jacOp (u := u) s).trans reg) (rayUnit n) a w
  have e : dist s q • fderiv ℝ u s (rayDir s q) = u s-u q := by
    rw [sat,smul_smul,mul_comm,l,rayScale]
  unfold outSlope
  conv_lhs =>
    lhs
    rw [← e,real_inner_smul_left,b]
  rw [mul_left_comm,← real_inner_smul_left,rayScale,sub_self]
#print axioms saturatedAdjoint
#print axioms outInitial

