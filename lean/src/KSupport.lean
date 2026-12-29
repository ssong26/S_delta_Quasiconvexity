import KQuad
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

def linearSupport (u : Plane → Plane) (c : ℝ) (p q s : Plane) : Plane →L[ℝ] ℝ :=
  c • innerSL ℝ (rayDir s q) - (innerSL ℝ (rayDir (u p) (u q))).comp (fderiv ℝ u s)

theorem supportQuad {u : Plane → Plane} {s x p q : Plane} {c C : ℝ}
    (hc : 0 < c) (n : s ≠ q) (ne : u p ≠ u q)
    (rem : ‖u x-u s-fderiv ℝ u s (x-s)‖ ≤ C*dist x s^2) :
    supportH u c p q x ≤ supportH u c p q s + linearSupport u c p q s (x-s) +
      (C+c/(2*dist s q))*dist x s^2 := by
  let b := rayDir (u p) (u q)
  have l := real_inner_le_norm b (-(u x-u s-fderiv ℝ u s (x-s)))
  rw [show ‖b‖ = 1 from rayUnit ne,one_mul,norm_neg,inner_neg_right,inner_sub_right,inner_sub_right] at l
  have d := mul_le_mul_of_nonneg_left (distQuadratic s q x n) hc.le
  rw [mul_add,show c*(dist x s^2/(2*dist s q)) = c/(2*dist s q)*dist x s^2 by ring] at d
  change c*dist x q - ⟪b,u x-u q⟫ ≤ c*dist s q - ⟪b,u s-u q⟫ +
    (c*⟪rayDir s q,x-s⟫ - ⟪b,fderiv ℝ u s (x-s)⟫) + _
  rw [inner_sub_right,inner_sub_right]
  linarith

theorem linearSupportNorm {u : Plane → Plane} {s p q : Plane} {c : ℝ}
    (hc : 0 < c) (n : s ≠ q) (ne : u p ≠ u q) (reg : X (jacobian u s) ≤ c) :
    ‖linearSupport u c p q s‖ ≤ 2*c := by
  refine (linearSupport u c p q s).opNorm_le_bound (by positivity) ?_
  intro v
  have a := norm_inner_le_norm (𝕜 := ℝ) (rayDir s q) v
  have b := norm_inner_le_norm (𝕜 := ℝ) (rayDir (u p) (u q)) (fderiv ℝ u s v)
  rw [rayUnit n,one_mul] at a
  rw [rayUnit ne,one_mul] at b
  change ‖c*⟪rayDir s q,v⟫-⟪rayDir (u p) (u q),fderiv ℝ u s v⟫‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos hc]
  have g := (fderiv ℝ u s).le_opNorm v
  have h := mul_le_mul_of_nonneg_right ((jacOp (u := u) s).trans reg) (norm_nonneg v)
  linarith [mul_le_mul_of_nonneg_left a hc.le]
#print axioms supportQuad
#print axioms linearSupportNorm

