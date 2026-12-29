import B1Stage
import B2Stage
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem normalize8 {p q x : Plane} (n : p ≠ q) (h : x ≠ q) :
    dist p q * dist (rayDir p q) (rayDir x q) ≤ 2*dist x p := by
  let v := rayDir x q
  have l : ‖dist x q • v-dist p q • v‖ ≤ dist x p := by
    rw [← sub_smul,norm_smul,show ‖v‖ = 1 from rayUnit h,mul_one,Real.norm_eq_abs]
    exact abs_dist_sub_le _ _ _
  rw [dist_eq_norm (rayDir p q),← Real.norm_of_nonneg (dist_nonneg (x := p) (y := q)),
    ← norm_smul,smul_sub,rayScale]
  have j : ‖p-q-dist x q • v‖ = dist x p := by
    unfold v;rw [rayScale,sub_sub_sub_cancel_right,← dist_eq_norm,dist_comm]
  linarith [norm_sub_le_norm_sub_add_norm_sub (p-q) (dist x q • v) (dist p q • v)]

theorem arcTurn8 {p q x e : Plane} {G C η : ℝ}
    (n : p ≠ q) (cp : 0 < C) (g : 0 < G) (g₁ : G ≤ 1) (hη : 0 < η)
    (small : 2*C*η < 1) (l : Real.sqrt G ≤ 2*C*dist p q)
    (a : dist e (rayDir p q) ≤ η*Real.sqrt G) (d : dist x p ≤ η*G) :
    x ≠ q ∧ dist e (rayDir x q) ≤ (1+4*C)*η*Real.sqrt G := by
  have t := Real.sqrt_pos.mpr g
  have s : G ≤ Real.sqrt G := by nlinarith [Real.sq_sqrt g.le,Real.sqrt_le_one.mpr g₁]
  have y : x ≠ q := by
    intro h
    subst x
    rw [dist_comm] at d
    linarith only [l,mul_lt_mul_of_pos_right small t,
      mul_le_mul_of_nonneg_left (d.trans (mul_le_mul_of_nonneg_left s hη.le)) cp.le]
  refine ⟨y,(dist_triangle _ (rayDir p q) _).trans ?_⟩
  have k : dist (rayDir p q) (rayDir x q) ≤ 4*C*η*Real.sqrt G := by
    apply le_of_mul_le_mul_left _ t
    have b := normalize8 n y
    linarith only [mul_le_mul_of_nonneg_right l
      (dist_nonneg (x := rayDir p q) (y := rayDir x q)),
      mul_le_mul_of_nonneg_left b cp.le,mul_le_mul_of_nonneg_left d cp.le,
      congrArg (fun a => C*η*a) (Real.sq_sqrt g.le)]
  linarith
#print axioms normalize8
#print axioms arcTurn8
