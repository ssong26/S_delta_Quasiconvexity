import Five8
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem tiltLength {u : Plane → Plane} {p q : Plane} {c ε M : ℝ}
    (n : p ≠ q) (ne : u p ≠ u q)
    (rem : ‖u q-u p-fderiv ℝ u p (q-p)‖ ≤ M*dist q p^2)
    (bad : slack u c p q < ε*dist p q) :
    tilt u c p q < ε+M*dist p q := by
  let b := rayDir (u p) (u q)
  let v := rayDir p q
  have g := real_inner_le_norm b (-(u q-u p-fderiv ℝ u p (q-p)))
  rw [show ‖b‖ = 1 from rayUnit ne,one_mul,norm_neg] at g
  have a := g.trans rem
  rw [neg_sub,← neg_sub p q,map_neg,← neg_sub (u p) (u q),sub_neg_eq_add,
    inner_add_right,inner_neg_right,← rayScale p q,← rayScale (u p) (u q),map_smul,
    real_inner_smul_right,real_inner_smul_right,dist_comm q p] at a
  change - (dist p q*⟪b,fderiv ℝ u p v⟫) + dist (u p) (u q)*⟪b,b⟫ ≤ _ at a
  rw [real_inner_self_eq_norm_sq,show ‖b‖ = 1 from rayUnit ne] at a
  unfold slack at bad
  change c-⟪b,fderiv ℝ u p v⟫ < _
  apply lt_of_mul_lt_mul_right _ (dist_pos.mpr n).le
  linarith only [a,bad]

theorem supportAt {u : Plane → Plane} {p q : Plane} (c : ℝ) (ne : u p ≠ u q) :
    supportH u c p q p = slack u c p q := by
  unfold supportH slack
  rw [← rayScale (u p) (u q),real_inner_smul_right,real_inner_self_eq_norm_sq,rayUnit ne]
  ring
#print axioms tiltLength
#print axioms supportAt
