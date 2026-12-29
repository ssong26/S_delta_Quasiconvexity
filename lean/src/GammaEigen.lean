import GammaCover
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

def diag8 (A : Mat) (i : Fin 2) := X A^2 - A 0 i ^2 - A 1 i ^2
def off8 (A : Mat) := A 0 0*A 0 1 + A 1 0*A 1 1
def eigen8 (A : Mat) (j : Bool) :=
  if j then diag8 A 1 • e0 + off8 A • e1 else off8 A • e0 + diag8 A 0 • e1

theorem diag8Trace (A : Mat) : diag8 A 0 + diag8 A 1 = X A^2-Y A^2 := by
  unfold diag8 X Y
  nlinarith only [(squares A).1,(squares A).2]

theorem diag8Det (A : Mat) : diag8 A 0*diag8 A 1 = off8 A^2 := by
  have z : diag8 A 0*diag8 A 1-off8 A^2 =
      X A^2*(diag8 A 0+diag8 A 1)-X A^4+A.det^2 := by
    unfold diag8 off8
    rw [Matrix.det_fin_two];ring
  rw [diag8Trace,← xyDet] at z
  linarith

theorem eigen8Top (A : Mat) (j : Bool) :
    ‖action A (eigen8 A j)‖ = X A * ‖eigen8 A j‖ := by
  have x : 0 ≤ X A := add_nonneg (nn A).1 (nn A).2
  have q (z : Plane) : (X A*‖z‖)^2 - ‖action A z‖^2 =
      diag8 A 0*(z 0)^2-2*off8 A*z 0*z 1+diag8 A 1*(z 1)^2 := by
    rw [actionSq,mul_pow,nsq];unfold diag8 off8;ring
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg x (norm_nonneg _))).mp
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [q]
  cases j <;> simp [eigen8,e0,e1,pair]
  · linarith only [congrArg (fun v => v*diag8 A 0) (diag8Det A)]
  · linarith only [congrArg (fun v => v*diag8 A 1) (diag8Det A)]

theorem eigen8Exists (A : Mat) (gap : |Y A| < X A) : ∃ j, eigen8 A j ≠ 0 := by
  by_contra! h
  have a := congrArg (fun v : Plane => v 1) (h false)
  have b := congrArg (fun v : Plane => v 0) (h true)
  simp [eigen8,e0,e1,pair] at a b
  nlinarith [diag8Trace A,sq_abs (Y A),abs_nonneg (Y A)]
#print axioms diag8Trace
#print axioms diag8Det
#print axioms eigen8Top
#print axioms eigen8Exists
