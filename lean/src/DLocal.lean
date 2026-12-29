import D3
open MeasureTheory Filter Topology Set
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {k l : NNReal}
theorem componentD (i : Fin 2) {x : Plane} (h : DifferentiableAt ℝ u x) (z : Plane) :
    fderiv ℝ (component u i) x z = fderiv ℝ u x z i := by
  let π : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have e := (π.hasFDerivAt (x := u x)).comp x h.hasFDerivAt
  change fderiv ℝ (π ∘ u) x z = _
  rw [e.fderiv];rfl
theorem jacAgree (hu : LipschitzWith k u) (hv : LipschitzWith l v) :
    ∀ᵐ x ∂μ, v x = u x → jacobian v x = jacobian u x := by
  have zero (i : Fin 2) := zeroDeriv ((componentLip hv i).sub (componentLip hu i))
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr zero),
    ae_restrict_of_ae (hu.ae_differentiableAt (μ := volume)),
    ae_restrict_of_ae (hv.ae_differentiableAt (μ := volume))] with x h a b e
  have eq (i : Fin 2) (z : Plane) : fderiv ℝ v x z i = fderiv ℝ u x z i := by
    have d := h i (by simp [component,e])
    let π : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    have p : DifferentiableAt ℝ (component u i) x := π.differentiableAt.comp x a
    have q : DifferentiableAt ℝ (component v i) x := π.differentiableAt.comp x b
    rw [fderiv_fun_sub q p,sub_eq_zero] at d
    rw [← componentD i a,← componentD i b,d]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian,eq]

def Gc (c : ℝ) (A : Mat) := A.det + 2*c*R A - c^2
theorem xyDet (A : Mat) : X A * Y A = A.det := by rw [detPR,X,Y];ring
theorem gcEq (c : ℝ) (A : Mat) : Gc c A = cost c (X A) (Y A) := by
  rw [Gc,detPR,cost,X,Y];ring
theorem Xnn (A : Mat) : 0 ≤ X A := add_nonneg (nn A).1 (nn A).2
theorem outsidePoint {d : ℝ} (hd : 0 < d) (A B : Mat) (hb : X B ≤ 1+d) :
    E1 B + d/(1+d)*(B.det-A.det+Gc (1+d) A) ≤ S d A := by
  have a := (lemma3 d _ _ hd (Xnn A) (YleX A)).1
  have b := (lemma3 d _ _ hd (Xnn B) (YleX B)).2.1 hb

  rw [xyDet] at a b
  rw [gcEq]
  unfold E1 S
  linarith only [a,b,(lemma2 d _ _ hd (YleX A)).1]

theorem bareI {F : Mat → ℝ} (h : Continuous F) (hu : LipschitzWith k u) :
    Integrable (fun x => F (jacobian u x)) μ := by simpa using jetI 0 hu h
theorem detInt (hu : LipschitzWith k u) : Integrable (fun x => (jacobian u x).det) μ :=
  bareI (F := Matrix.det) (by fun_prop) hu
theorem gcInt (c : ℝ) (hu : LipschitzWith k u) : Integrable (fun x => Gc c (jacobian u x)) μ := by
  apply bareI _ hu
  unfold Gc
  have := Rc
  fun_prop
theorem eInt (hu : LipschitzWith k u) : Integrable (fun x => E1 (jacobian u x)) μ := by
  have xm : Measurable (fun x => X (jacobian u x)) := by simpa using xM 0 u
  exact Integrable.piecewise (s := {x | X (jacobian u x) ≤ 1})
    (measurableSet_le xm measurable_const).nullMeasurableSet (integrable_const 0).integrableOn
    (bareI (F := fun B => (X B-1)*(1-Y B))
      ((Xc.sub continuous_const).mul (continuous_const.sub Yc)) hu).integrableOn

theorem detAffine (A : Mat) (hu : LipschitzWith k u) (hp : AffPer A u) :
    (∫ x, (jacobian u x).det ∂μ) = A.det := by
  have hl : LipschitzWith (k + ‖action A‖₊) (perPart A u) :=
    hu.sub (action A).lipschitzWith
  have e : deform A (perPart A u) = u := by ext x; simp [deform,perPart]
  have eq := (jacDeform A hl).trans (jacEq A hl)
  rw [e] at eq
  have h (i : Fin 2) : Per (component (perPart A u) i) :=
    fun x n => by unfold component;rw [partPer hp]
  exact (integral_congr_ae (eq.mono fun x hx => congrArg Matrix.det hx)).trans
    (detMean A (componentLip hl 0) (componentLip hl 1) (h 0) (h 1))

theorem eAffine (A : Mat) (ha : X A ≤ 1) (hu : LipschitzWith k u) (hp : AffPer A u) :
    0 ≤ ∫ x, E1 (jacobian u x) ∂μ := by
  have hl : LipschitzWith (k + ‖action A‖₊) (perPart A u) :=
    hu.sub (action A).lipschitzWith
  have e : deform A (perPart A u) = u := by ext x; simp [deform,perPart]
  have eq := jacDeform A hl
  rw [e] at eq
  have h := E1_quasiconvex A _ hl (partPer hp)
  have z : E1 A = 0 := by rw [E1,E,ite_eq_left ha]
  rw [z] at h
  exact h.trans_eq (integral_congr_ae (eq.symm.mono fun x hx => congrArg E1 hx))
#print axioms componentD
#print axioms jacAgree
#print axioms xyDet
#print axioms gcEq
#print axioms Xnn
#print axioms outsidePoint
#print axioms bareI
#print axioms detInt
#print axioms gcInt
#print axioms eInt
#print axioms detAffine
#print axioms eAffine

