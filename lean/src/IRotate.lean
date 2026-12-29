import ILocal
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey

def reflectLine (e : Facing) : Plane → Plane := fun x => fromLine e (x 0) (x 1)
theorem reflectTwice (e : Facing) (x : Plane) : reflectLine e (reflectLine e x) = x := by
  ext i
  fin_cases i <;> simp [reflectLine,fromLine,pair] <;>
    linarith [congrArg (fun t : ℝ => t*x 0) (coordUnit e),congrArg (fun t : ℝ => t*x 1) (coordUnit e)]
def lineIsoEquiv (e : Facing) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := reflectLine e
  invFun := reflectLine e
  left_inv := reflectTwice e
  right_inv := reflectTwice e
  map_add' x y := by ext i;fin_cases i <;> simp [reflectLine,fromLine,pair] <;> ring
  map_smul' a x := by ext i;fin_cases i <;> simp [reflectLine,fromLine,pair] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [nsq,nsq]
    simp [reflectLine,fromLine,pair]
    linarith [congrArg (fun t : ℝ => t*((x 0)^2+(x 1)^2)) (coordUnit e)]
def rotated (e : Facing) : ℝ × ℝ ≃ᵐ Plane :=
  planePair.trans (lineIsoEquiv e).toHomeomorph.toMeasurableEquiv
theorem rotatedMP (e : Facing) : MeasurePreserving (rotated e)
    ((volume : Measure ℝ).prod volume) volume :=
  (lineIsoEquiv e).measurePreserving.comp planePairMP
theorem rotatedEq (e : Facing) (z r : ℝ) : rotated e (z,r) = fromLine e z r := by
  change reflectLine e (planePair (z,r)) = _
  rw [planePairEq]
  rfl
#print axioms reflectTwice
#print axioms rotatedMP
#print axioms rotatedEq
