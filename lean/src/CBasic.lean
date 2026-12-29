import Final
import CAlgebra
open MeasureTheory Filter Topology
noncomputable section
namespace Morrey
variable {φ : Plane → Plane} {K : NNReal}
theorem E1_quasiconvex (A : Mat) (φ : Plane → Plane) {K : NNReal}
    (hlip : LipschitzWith K φ) (hper : Periodic2 φ) :
    E1 A ≤ ∫ x, E1 (A+jacobian φ x) ∂μ := by
  have hp (i : Fin 2) : Per (component φ i) := fun x n => by unfold component;rw [hper]
  have f := componentLip hlip 0
  have g := componentLip hlip 1
  have a := affineLip (row A 0) f
  have b := affineLip (row A 1) g
  have eq := jacEq A hlip
  have li : Integrable (fun x => L (A+jacobian φ x)) μ :=
    (LI a b).congr (eq.symm.mono fun x h => congrArg L h)
  have di' : Integrable (fun x => (A+jacobian φ x).det) μ :=
    (detI a b).congr (eq.symm.mono fun x h => congrArg Matrix.det h)
  have dm' : (∫ x, (A+jacobian φ x).det ∂μ) = A.det :=
    (integral_congr_ae (eq.mono fun x h => congrArg Matrix.det h)).trans
      (detMean A f g (hp 0) (hp 1))
  simp_rw [Eeq]
  rw [integral_sub li di',dm']
  linarith [L_quasiconvex A φ hlip hper]
def mirror (d : ℝ) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pair (d⁻¹*x 0) (-(d⁻¹*x 1))
      map_add' := by intro x y;ext i;fin_cases i <;> simp [pair] <;> ring
      map_smul' := by intro r x;ext i;fin_cases i <;> simp [pair] <;> ring }
theorem mirrorEq (d : ℝ) (A : Mat) (hl : LipschitzWith K φ) :
    (fun x => leftJ d (A+jacobian φ x)) =ᵐ[μ]
      fun x => leftJ d A + jacobian (mirror d ∘ φ) x := by
  filter_upwards [ae_restrict_of_ae (hl.ae_differentiableAt (μ := volume))] with x h
  have hd := ((mirror d).hasFDerivAt (x := φ x)).comp x h.hasFDerivAt
  have e (v : Plane) : fderiv ℝ (mirror d ∘ φ) x v =
      pair (d⁻¹*(fderiv ℝ φ x v) 0) (-(d⁻¹*(fderiv ℝ φ x v) 1)) := by rw [hd.fderiv];rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftJ,jacobian,e,pair] <;> ring
theorem U_quasiconvex (d : ℝ) (hd : 0 < d) (A : Mat) (φ : Plane → Plane) {K : NNReal}
    (hl : LipschitzWith K φ) (hp : Periodic2 φ) :
    U d A ≤ ∫ x, U d (A+jacobian φ x) ∂μ := by
  have he : Periodic2 (mirror d ∘ φ) := fun x n => by simp only [Function.comp_apply,hp x n]
  have h := L_quasiconvex (leftJ d A) _ ((mirror d).lipschitzWith.comp hl) he
  simp_rw [Uleft hd]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact h.trans_eq (integral_congr_ae ((mirrorEq d A hl).symm.mono fun x e => congrArg L e))

#print axioms E1_quasiconvex
#print axioms mirrorEq
#print axioms U_quasiconvex
