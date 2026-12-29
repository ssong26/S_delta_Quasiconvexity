import KTurn
open Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey

theorem lockScalar {c y a b d e u v : ℝ} (hc : 0 < c) (ed : e ≤ d) (he : 0 ≤ e)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hu : d ≤ |u|+d^2/2) (hv : |v| ≤ e)
    (eq : c*((1-d^2/2)*b+u*a) = (1-e^2/2)*(c*b)+v*(y*a))
    (small : c*d < (c-|y|)*|a|) : d = 0 := by
  have hd := he.trans ed
  by_contra ne
  have pd := lt_of_le_of_ne hd (Ne.symm ne)
  have big : c*|u| * |a| ≤ c*(d^2/2)+d*|y| * |a| := by
    have l : c*u*a = c*((d^2-e^2)/2)*b+v*y*a := by linarith
    have g := abs_add_le (c*((d^2-e^2)/2)*b) (v*y*a)
    rw [← l,abs_mul,abs_mul,abs_of_pos hc,abs_mul,abs_mul,abs_of_pos hc,
      abs_of_nonneg (show 0 ≤ (d^2-e^2)/2 by nlinarith),abs_mul,abs_mul] at g
    refine g.trans (add_le_add ?_ ?_)
    · calc
        _ ≤ c*((d^2-e^2)/2)*1 := mul_le_mul_of_nonneg_left hb (mul_nonneg hc.le (by nlinarith))
        _ ≤ _ := by rw [mul_one];exact mul_le_mul_of_nonneg_left (by nlinarith) hc.le
    · gcongr
      exact hv.trans ed
  have l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le) (abs_nonneg a)
  have k := mul_le_mul_of_nonneg_left ha (show 0 ≤ c*d^2 by positivity)
  linarith [mul_lt_mul_of_pos_right small pd]

theorem nearLock {p t b a z T : Plane} {u : Plane → Plane} {c : ℝ}
    (hc : 0 < c) (lev : X (jacobian u p) = c)
    (sat : fderiv ℝ u p t = c • b) (ht : ‖t‖ = 1) (hb : ‖b‖ = 1)
    (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) (hT : ‖T‖ = 1)
    (contract : dist z b ≤ dist a t)
    (tan : c*⟪a,T⟫ = ⟪z,fderiv ℝ u p T⟫)
    (small : c*dist a t < (c-|Y (jacobian u p)|)*|areaSign 0 t T|) :
    a = t ∧ z = b := by
  have l := saturatedAdjoint hc ((jacOp (u := u) p).trans lev.le) ht
    (by rw [sat,norm_smul,hb,mul_one,Real.norm_eq_abs,abs_of_pos hc]) T
  rw [sat,real_inner_smul_left,sq,mul_assoc] at l
  have f := mul_left_cancel₀ hc.ne' l
  obtain ⟨d,_,k⟩ := turnBounds ht ha
  obtain ⟨e,g,_⟩ := turnBounds hb hz
  rw [frameDot ht a T,frameDot hb z _,d,e,f,← nearRatio hc lev sat T] at tan
  have h := frameDot ht T T
  rw [real_inner_self_eq_norm_sq,hT] at h
  have m : |areaSign 0 t T| ≤ 1 := by
    rw [abs_le];constructor <;> nlinarith [sq_nonneg ⟪t,T⟫]
  have n : |⟪t,T⟫| ≤ 1 := by
    rw [abs_le];constructor <;> nlinarith [sq_nonneg (areaSign 0 t T)]
  have r := lockScalar hc contract dist_nonneg m n k g tan small
  exact ⟨dist_eq_zero.mp r,dist_eq_zero.mp (le_antisymm (contract.trans_eq r) dist_nonneg)⟩
#print axioms lockScalar
#print axioms nearLock

