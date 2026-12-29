import A8Normal
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey

theorem normalTube8 {f : Plane → ℝ} {S E : Set Plane} {π : Plane → Plane}
    {D m L : ℝ} (hD : 0 < D) (hm : 0 < m) (small : L*D ≤ m)
    (sub : MapsTo π S E) (close : ∀ p ∈ S, dist p (π p) ≤ D)
    (reg : ∀ p ∈ S, m ≤ ‖grad f (π p)‖)
    (normal : ∀ p ∈ S, areaSign 0 (grad f (π p)) (p-π p) = 0)
    (lip : ∀ x ∈ S, ∀ y ∈ S, dist (π x) (π y) ≤ D →
      dist (grad f (π x)) (grad f (π y)) ≤ L*dist (π x) (π y)) :
    volume S ≤ μH[1] E * ENNReal.ofReal (16*D) := by
  apply tube8 hD sub close
  intro y hy
  let a := grad f (π y)
  have n : 0 < ‖a‖ := hm.trans_le (reg y hy)
  have unit : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ n.ne']
  let e : Facing := (⟨_,mem_sphere_zero_iff_norm.mpr unit⟩,0)
  refine ⟨e,?_⟩
  intro x hx dx
  let b := grad f (π x)
  let v := x-π x
  have z : areaSign 0 b v = 0 := normal x hx
  have eq : ‖a‖*(crossCoord e x-crossCoord e (π x)) = areaSign 0 (a-b) v := by
    simp [crossCoord,e,areaSign,v] at z ⊢
    field_simp
    linear_combination z
  have gram (p q : Plane) : ‖p‖^2*‖q‖^2 = ⟪p,q⟫^2 + areaSign 0 p q^2 := by
    simp only [nsq,dot,areaSign,PiLp.zero_apply,sub_zero];ring
  have t : |areaSign 0 (a-b) v| ≤ ‖a-b‖*‖v‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,gram]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h : |crossCoord e x-crossCoord e (π x)| ≤ dist (π x) (π y) := by
    apply le_of_mul_le_mul_left _ n
    rw [← abs_of_pos n,← abs_mul,eq,abs_of_pos n]
    refine t.trans ?_
    rw [← dist_eq_norm,dist_comm a b,show ‖v‖ = dist x (π x) from (dist_eq_norm _ _).symm]
    refine (mul_le_mul (lip x hx y hy dx) (close x hx) dist_nonneg
      (dist_nonneg.trans (lip x hx y hy dx))).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (small.trans (reg y hy)) dist_nonneg
  exact (abs_sub_le _ (crossCoord e (π x)) _).trans (by linarith [cross8 e (π x) (π y)])
#print axioms normalTube8
