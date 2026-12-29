import EightSets
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem support8Deriv {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) (c : ℝ) {p q x : Plane}
    (n : x ≠ q) (v : Plane) :
    fderiv ℝ (supportH u c p q) x v =
      c*⟪rayDir x q,v⟫ - ⟪rayDir (u p) (u q), fderiv ℝ u x v⟫ := by
  have a : DifferentiableAt ℝ (fun z => dist z q) x :=
    differentiableAt_id.dist ℝ (differentiableAt_const q) n
  have d := a.hasFDerivAt
  rw [distDerivative n] at d
  have h := (hs.differentiable (by simp) x).hasFDerivAt.sub_const (u q)
  have e := (innerSL ℝ (rayDir (u p) (u q))).hasFDerivAt.comp x h
  exact DFunLike.congr_fun ((d.const_mul c).sub e).fderiv v

theorem pair8Nonzero {u : Plane → Plane} {c ε β : ℝ} {K : Set Plane}
    (e : ε < c) {z : Plane × Plane} (m : z ∈ pairs8 u c ε β K) :
    z.1 ≠ z.2 ∧ u z.1 ≠ u z.2 := by
  have h := m.2.2
  unfold slack at h
  have a : z.1 ≠ z.2 := by intro l; simp [l] at h
  exact ⟨a,dist_pos.mp (by linarith [mul_lt_mul_of_pos_right e (dist_pos.mpr a)])⟩

theorem gradient8 {B : Op} {b t : Plane} {c : ℝ} (hc : 0 < c) (op : ‖B‖ ≤ c)
    (hb : ‖b‖ = 1) (ht : ‖t‖ = 1) :
    ‖c • innerSL ℝ t - (innerSL ℝ b).comp B‖ ≤
      Real.sqrt (2*c)*Real.sqrt (c-⟪b,B t⟫) := by
  let L := (innerSL ℝ b).comp B
  let y := (InnerProductSpace.toDual ℝ Plane).symm L
  have h : ‖y‖ ≤ c := by
    have l : ‖L‖ ≤ c := by
      apply L.opNorm_le_bound hc.le
      intro v
      have d := norm_inner_le_norm (𝕜 := ℝ) b (B v)
      rw [hb,one_mul] at d
      exact d.trans ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right op (norm_nonneg _)))
    simpa [y] using l
  have j : ⟪t,y⟫ = ⟪b,B t⟫ := by
    rw [real_inner_comm]
    change InnerProductSpace.toDual ℝ Plane y t = L t
    rw [show InnerProductSpace.toDual ℝ Plane y = L from LinearIsometryEquiv.apply_symm_apply _ _]
  have e : c • innerSL ℝ t - L = InnerProductSpace.toDual ℝ Plane (c • t-y) := by
    rw [map_sub,map_smul,show InnerProductSpace.toDual ℝ Plane y = L from LinearIsometryEquiv.apply_symm_apply _ _]
    rfl
  change ‖c • innerSL ℝ t - L‖ ≤ _
  rw [e,LinearIsometryEquiv.norm_map,← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [norm_sub_sq_real,norm_smul,ht,Real.norm_eq_abs,abs_of_pos hc,real_inner_smul_left,j]
  nlinarith [norm_nonneg y]
#print axioms support8Deriv
#print axioms pair8Nonzero
#print axioms gradient8
