import QC
open MeasureTheory Filter Topology
noncomputable section
namespace Morrey
def Periodic2 (φ : Plane → Plane) : Prop := ∀ x n, φ (x+shift n) = φ x
def jacobian (φ : Plane → Plane) (x : Plane) : Mat :=
  !![(fderiv ℝ φ x e0) 0,(fderiv ℝ φ x e1) 0;
     (fderiv ℝ φ x e0) 1,(fderiv ℝ φ x e1) 1]
def component (φ : Plane → Plane) (i : Fin 2) (x : Plane) : ℝ := φ x i
theorem componentLip {φ : Plane → Plane} {K : NNReal} (h : LipschitzWith K φ) (i : Fin 2) :
    LipschitzWith K (component φ i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine le_trans ?_ (h.dist_le_mul x y)
  rw [dist_eq_norm,dist_eq_norm]
  exact PiLp.norm_apply_le (φ x - φ y) i
theorem jacEq (A : Mat) {φ : Plane → Plane} {K : NNReal} (h : LipschitzWith K φ) :
    (fun x => A + jacobian φ x) =ᵐ[μ]
      J (W (row A 0) (component φ 0)) (W (row A 1) (component φ 1)) := by
  filter_upwards [ae_restrict_of_ae (h.ae_differentiableAt (μ := volume)),
    affineDer (row A 0) e0 (componentLip h 0),affineDer (row A 0) e1 (componentLip h 0),
    affineDer (row A 1) e0 (componentLip h 1),affineDer (row A 1) e1 (componentLip h 1)] with x d a b c e
  have eq (i : Fin 2) (v : Plane) : der (component φ i) v x = (fderiv ℝ φ x v) i := by
    let π : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    have hd := (π.hasFDerivAt (x := φ x)).comp x d.hasFDerivAt
    change (fderiv ℝ (π ∘ φ) x) v = _
    rw [hd.fderiv];rfl
  unfold J
  rw [a,b,c,e]
  simp only [eq,dot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [row,pair,e0,e1,jacobian]
theorem L_quasiconvex (A : Mat) (φ : Plane → Plane) {K : NNReal}
    (hlip : LipschitzWith K φ) (hper : Periodic2 φ) :
    L A ≤ ∫ x, L (A + jacobian φ x) ∂μ := by
  have hp (i : Fin 2) : Per (component φ i) := fun x n => by unfold component;rw [hper]
  refine (QCrows A (componentLip hlip 0) (componentLip hlip 1) (hp 0) (hp 1)).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [jacEq A hlip] with x h
  rw [h]
#print axioms componentLip
#print axioms jacEq
#print axioms L_quasiconvex
