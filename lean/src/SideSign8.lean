import B2Compare8
import E1Stage
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem sideSign8 {f : Plane → ℝ} {s p e : Plane} {o : Bool} {w M : ℝ}
    (hp : 0 < dist p s) (hw : 0 < w)
    (proj : projection8 e o p s)
    (q : ‖f p-f s-fderiv ℝ f s (p-s)‖ ≤ M*dist p s^2)
    (err : |f s-f p-w*dist p s| ≤ w*dist p s/10)
    (small : M*dist p s ≤ w/10) :
    w/2 ≤ (if o then -(fderiv ℝ f s e) else fderiv ℝ f s e) := by
  have eq : p-s = (if o then dist p s else -dist p s) • e :=
    sub_eq_iff_eq_add.mpr (by rw [add_comm];exact proj)
  rw [eq,map_smul,smul_eq_mul,Real.norm_eq_abs] at q
  apply le_of_mul_le_mul_right _ hp
  split at q <;> rename_i h
  · rw [if_pos h]
    linarith [(abs_le.mp q).1,(abs_le.mp err).1,mul_le_mul_of_nonneg_right small hp.le,mul_pos hw hp]
  · rw [if_neg h]
    linarith [(abs_le.mp q).1,(abs_le.mp err).1,mul_le_mul_of_nonneg_right small hp.le,mul_pos hw hp]
#print axioms sideSign8

theorem sameSide8 {F : Plane →L[ℝ] ℝ} {e e' v v' : Plane} {o : Bool} {w R D : ℝ}
    (a : w/2 ≤ (if o then -(F e) else F e))
    (b : w/2 ≤ (if o then -(F e') else F e'))
    (l : dist e v + dist e' v' ≤ R)
    (j : min (dist v v') (dist v (-v')) ≤ D)
    (small : ‖F‖*(R+D) < w) :
    dist e e' ≤ R+D := by
  rcases min_le_iff.mp j with m|m
  · linarith [dist_triangle e v e',dist_triangle_right v e' v']
  · have h : dist e (-e') ≤ R+D := by
      have t := dist_triangle e v (-e')
      have u := dist_triangle v (-v') (-e')
      rw [dist_neg_neg,dist_comm v' e'] at u
      linarith
    have q := (F.le_opNorm (e- -e')).trans
      (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm] : ‖e- -e'‖ ≤ R+D) (norm_nonneg _))
    rw [map_sub,map_neg,Real.norm_eq_abs] at q
    cases o <;> simp at a b <;> linarith [abs_le.mp q]
#print axioms sameSide8
