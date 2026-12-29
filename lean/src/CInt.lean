import CBasic
open MeasureTheory Filter Topology
noncomputable section
namespace Morrey
variable {φ : Plane → Plane} {K : NNReal}
abbrev Op := Plane →L[ℝ] Plane
def jet (A : Mat) (B : Op) : Mat := A + !![(B e0) 0,(B e1) 0;(B e0) 1,(B e1) 1]
theorem jetC (A : Mat) : Continuous (jet A) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [jet] <;> fun_prop
theorem Pc : Continuous P := by
  have c (i j : Fin 2) : Continuous (fun A : Mat => A i j) := continuous_apply_apply i j
  unfold P;fun_prop
theorem Rc : Continuous R := by
  have c (i j : Fin 2) : Continuous (fun A : Mat => A i j) := continuous_apply_apply i j
  unfold R;fun_prop
theorem Xc : Continuous X := Pc.add Rc
theorem Yc : Continuous Y := Pc.sub Rc
theorem ellC (d : ℝ) : Continuous (ellD d) := by
  unfold ellD ell
  exact continuous_const.mul ((Xc.sub Yc).sub continuous_const)
theorem jetI {V : Type} [NormedAddCommGroup V] (A : Mat) (hl : LipschitzWith K φ)
    {H : Mat → V} (hc : Continuous H) : Integrable (fun x => H (A+jacobian φ x)) μ := by
  have c := hc.comp (jetC A)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Op) (K:ℝ)).exists_bound_of_continuousOn c.continuousOn
  apply (integrable_const C).mono' (c.comp_aestronglyMeasurable
    (measurable_fderiv ℝ φ).aestronglyMeasurable)
  filter_upwards with x
  apply hC
  rw [Metric.mem_closedBall,dist_zero_right]
  exact norm_fderiv_le_of_lipschitz ℝ hl
theorem xM (A : Mat) (φ : Plane → Plane) : Measurable (fun x => X (A+jacobian φ x)) :=
  (Xc.comp (jetC A)).measurable.comp (measurable_fderiv ℝ φ)
theorem yM (A : Mat) (φ : Plane → Plane) : Measurable (fun x => Y (A+jacobian φ x)) :=
  (Yc.comp (jetC A)).measurable.comp (measurable_fderiv ℝ φ)
theorem GI (d : ℝ) (A : Mat) (hl : LipschitzWith K φ) :
    Integrable (fun x => Gd d (A+jacobian φ x)) μ := by
  have m := (measurableSet_le ((xM A φ).sub (measurable_const (a := (1:ℝ)))) (measurable_const (a := d))).inter
    (measurableSet_le ((measurable_const (a := (1:ℝ))).sub (yM A φ)) (measurable_const (a := d)))
  exact Integrable.piecewise (s := {x | X (A+jacobian φ x)-1 ≤ d ∧ 1-Y (A+jacobian φ x) ≤ d})
    (by exact m.nullMeasurableSet)
    (jetI A hl (H := fun B => (X B-1)*(1-Y B))
      ((Xc.sub continuous_const).mul (continuous_const.sub Yc))).integrableOn
    (jetI A hl (ellC d)).integrableOn
theorem SI (d : ℝ) (A : Mat) (hl : LipschitzWith K φ) :
    Integrable (fun x => S d (A+jacobian φ x)) μ := by
  exact Integrable.piecewise (s := {x | X (A+jacobian φ x) ≤ 1})
    (measurableSet_le (xM A φ) measurable_const).nullMeasurableSet
    (jetI A hl (H := fun B => max 0 (ellD d B)) (continuous_const.max (ellC d))).integrableOn
    (GI d A hl).integrableOn
theorem UI {d : ℝ} (hd : 0 < d) (A : Mat) (hl : LipschitzWith K φ) :
    Integrable (fun x => U d (A+jacobian φ x)) μ := by
  simp_rw [Uform hd]
  exact Integrable.piecewise (s := {x | X (A+jacobian φ x) ≤ d})
    (measurableSet_le (xM A φ) measurable_const).nullMeasurableSet
    (jetI A hl (H := fun B => R B^2-P B^2) ((Rc.pow 2).sub (Pc.pow 2))).integrableOn
    (jetI A hl (H := fun B => 2*d*R B-d^2)
      ((continuous_const.mul Rc).sub continuous_const)).integrableOn

#print axioms jetC
#print axioms Pc
#print axioms Rc
#print axioms Xc
#print axioms Yc
#print axioms ellC
#print axioms jetI
#print axioms xM
#print axioms yM
#print axioms GI
#print axioms SI
#print axioms UI
