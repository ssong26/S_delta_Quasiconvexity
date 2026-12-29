import KIdentity
open Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey

theorem rayContraction {u : Plane → Plane} {K : Set Plane} {p q r : Plane} {c : ℝ}
    (hc : 0 < c) (hk : allowed u c K) (mq : q ∈ K) (mr : r ∈ K)
    (nq : p ≠ q) (nr : p ≠ r) (sq : slack u c p q = 0) (sr : slack u c p r = 0) :
    dist (rayDir (u p) (u q)) (rayDir (u p) (u r)) ≤ dist (rayDir p q) (rayDir p r) := by
  have a := (sub_eq_zero.mp sq).symm
  have b := (sub_eq_zero.mp sr).symm
  have l := hk.2.2.dist_le_mul q mq r mr
  rw [Real.coe_toNNReal _ hc.le] at l
  have w (x y z : Plane) : dist y z = ‖dist x y • rayDir x y - dist x z • rayDir x z‖ := by
    rw [rayScale,rayScale,sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm]
  have h := pow_le_pow_left₀ dist_nonneg l 2
  have x := rayUnit (dist_pos.mp (a.symm ▸ mul_pos hc (dist_pos.mpr nq)))
  have y := rayUnit (dist_pos.mp (b.symm ▸ mul_pos hc (dist_pos.mpr nr)))
  rw [w (u p),w p q r,a,b,mul_pow,norm_sub_sq_real,norm_sub_sq_real] at h
  simp only [norm_smul,real_inner_smul_left,real_inner_smul_right,x,y,rayUnit nq,rayUnit nr,
    Real.norm_eq_abs,abs_of_pos (mul_pos hc (dist_pos.mpr nq)),abs_of_pos (mul_pos hc (dist_pos.mpr nr)),
    abs_of_nonneg dist_nonneg] at h
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,
    x,y,rayUnit nq,rayUnit nr]
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hc) (mul_pos (dist_pos.mpr nq) (dist_pos.mpr nr)))
  linarith

theorem frameDot {a : Plane} (ha : ‖a‖ = 1) (x y : Plane) :
    ⟪x,y⟫ = ⟪a,x⟫ * ⟪a,y⟫ + areaSign 0 a x * areaSign 0 a y := by
  have g := nsq a
  rw [ha,one_pow] at g
  simp only [dot,areaSign,PiLp.zero_apply,sub_zero]
  linear_combination (x 0*y 0+x 1*y 1)*g

theorem turnBounds {a x : Plane} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) :
    ⟪a,x⟫ = 1-dist x a^2/2 ∧ |areaSign 0 a x| ≤ dist x a ∧
      dist x a ≤ |areaSign 0 a x| + dist x a^2/2 := by
  have l : ⟪a,x⟫ = 1-dist x a^2/2 := by
    rw [dist_comm,dist_eq_norm,norm_sub_sq_real,ha,hx];ring
  have g := frameDot ha x x
  rw [real_inner_self_eq_norm_sq,hx,l] at g
  have k : |areaSign 0 a x|^2 + (dist x a^2/2)^2 = dist x a^2 := by
    rw [sq_abs];linarith
  refine ⟨l,?_,?_⟩
  · nlinarith [sq_nonneg (dist x a^2/2),dist_nonneg (x := x) (y := a)]
  · have p := mul_nonneg (abs_nonneg (areaSign 0 a x)) (sq_nonneg (dist x a))
    nlinarith [abs_nonneg (areaSign 0 a x),sq_nonneg (dist x a)]
#print axioms rayContraction
#print axioms frameDot
#print axioms turnBounds
