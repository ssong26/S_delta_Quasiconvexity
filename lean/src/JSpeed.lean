import JIdentity
import GArea
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem sliceSpeed {f : ℝ → ℝ} {k : NNReal} (lip : LipschitzWith k f)
    {T : Set ℝ} (mt : MeasurableSet T) :
    volume (f '' T) ≤ ∫⁻ w in T, ENNReal.ofReal |deriv f w| := by
  let N := {x | ¬ DifferentiableAt ℝ f x}
  have hn : volume N = 0 := ae_iff.mp (lip.ae_differentiableAt (μ := volume))
  let V := toMeasurable volume N
  have nv : volume V = 0 := (measure_toMeasurable N).trans hn
  have zn : volume (f '' V) = 0 := by
    have h := lip.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num) V
    simpa [hausdorffMeasure_real,nv] using h
  have d (x) (m : x ∈ T \ V) : HasFDerivWithinAt f
      (deriv f x • (1 : ℝ →L[ℝ] ℝ)) (T \ V) x := by
    have a : DifferentiableAt ℝ f x := by
      by_contra b
      exact m.2 (subset_toMeasurable volume N b)
    convert a.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt using 1
    ext y
    simp [mul_comm]
  have h := addHaar_image_le_lintegral_abs_det_fderiv volume
    (mt.diff (measurableSet_toMeasurable volume N)) d
  have e (a : ℝ) : (a • (1 : ℝ →L[ℝ] ℝ)).det = a := by
    change LinearMap.det (a • (1 : ℝ →ₗ[ℝ] ℝ)) = a
    simp [LinearMap.det_smul]
  simp only [e] at h
  calc
    _ ≤ volume (f '' (T \ V) ∪ f '' V) := measure_mono (by
      rw [← image_union];exact image_mono (by grind))
    _ ≤ _ := (measure_union_le _ _).trans (by rw [zn,add_zero];exact h.trans (lintegral_mono_set sdiff_subset))
#print axioms sliceSpeed

def crossMap (e : Facing) : Plane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := crossCoord e
      map_add' := by intros; simp [crossCoord];ring
      map_smul' := by intros; simp [crossCoord];ring }

theorem projectionSpeed (e : Facing) {p : ℝ → Plane} {k : NNReal}
    (lip : LipschitzWith k p) {T : Set ℝ} (mt : MeasurableSet T) :
    volume ((crossCoord e ∘ p) '' T) ≤ ∫⁻ w in T, ENNReal.ofReal |crossCoord e (deriv p w)| := by
  refine (sliceSpeed ((crossMap e).lipschitzWith.comp lip) mt).trans_eq ?_
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [lip.ae_differentiableAt (μ := volume)] with w h
  rw [((crossMap e).hasFDerivAt.comp_hasDerivAt w h.hasDerivAt).deriv]
  rfl

theorem endExtend {S : Set ℝ} {p : ℝ → Plane} {k : NNReal} (lip : LipschitzOnWith k p S) :
    ∃ (f : ℝ → Plane) (L : NNReal), LipschitzWith L f ∧ EqOn f p S := by
  have h (j : Fin 2) : LipschitzOnWith k (fun w => p w j) S :=
    fun x a y b => (PiLp.edist_apply_le (p x) (p y) j).trans (lip a b)
  choose q l e using (fun j => (h j).extend_real)
  have g : LipschitzWith k (fun w j => q j w) := by
    intro x y
    rw [edist_pi_def]
    exact Finset.sup_le fun j _ => l j x y
  refine ⟨_,_,(PiLp.lipschitzWith_toLp 2 (fun _ : Fin 2 => ℝ)).comp g,?_⟩
  intro x m
  ext j
  exact (e j m).symm
#print axioms projectionSpeed
#print axioms endExtend

