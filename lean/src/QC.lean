import A2
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
def J (f g : Plane → ℝ) (x : Plane) : Mat := !![der f e0 x,der f e1 x;der g e0 x,der g e1 x]
def row (A : Mat) (i : Fin 2) := pair (A i 0) (A i 1)
variable {f g : Plane → ℝ} {K M : NNReal}
theorem dJ (f g : Plane → ℝ) (x : Plane) : (J f g x).det =
    der f e0 x * der g e1 x - der f e1 x * der g e0 x := by rw [Matrix.det_fin_two];rfl
theorem detI (hf : LipschitzWith K f) (hg : LipschitzWith M g) :
    Integrable (fun x => (J f g x).det) μ := by
  simp_rw [dJ];exact (dpi hf hg _ _).sub (dpi hf hg _ _)
theorem detMean (A : Mat) (hf : LipschitzWith K f) (hg : LipschitzWith M g)
    (hp : Per f) (hq : Per g) :
    (∫ x, (J (W (row A 0) f) (W (row A 1) g) x).det ∂μ) = A.det := by
  simp_rw [dJ]
  rw [integral_sub (dpi (affineLip _ hf) (affineLip _ hg) _ _)
    (dpi (affineLip _ hf) (affineLip _ hg) _ _),
    affineProd _ _ _ _ hf hg hp hq,affineProd _ _ _ _ hf hg hp hq,
    mixed hf hg hp hq e0 e1,add_sub_add_right_eq_sub,Matrix.det_fin_two]
  simp [dot,row,pair,e0,e1]
theorem Jp (f g : Plane → ℝ) (x : Plane) : P (J f g x) =
    Real.sqrt ((der f e0 x+der g e1 x)^2+(der g e0 x-der f e1 x)^2)/2 := rfl
theorem Jr (f g : Plane → ℝ) (x : Plane) : R (J f g x) =
    Real.sqrt ((der f e0 x-der g e1 x)^2+(der g e0 x+der f e1 x)^2)/2 := rfl
theorem LI (hf : LipschitzWith K f) (hg : LipschitzWith M g) :
    Integrable (fun x => L (J f g x)) μ := by
  have pm : Measurable (fun x => P (J f g x)) := by
    simp_rw [Jp]; have := dm f e0; have := dm f e1; have := dm g e0; have := dm g e1;fun_prop
  have rm : Measurable (fun x => R (J f g x)) := by
    simp_rw [Jr]; have := dm f e0; have := dm f e1; have := dm g e0; have := dm g e1;fun_prop
  have pi : Integrable (fun x => P (J f g x)) μ := by
    let C := (K:ℝ)*‖e0‖+(M:ℝ)*‖e1‖
    let D := (M:ℝ)*‖e0‖+(K:ℝ)*‖e1‖
    apply (integrable_const (Real.sqrt (C^2+D^2)/2)).mono' pm.aestronglyMeasurable
    filter_upwards with x
    rw [Jp,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.sqrt_le_sqrt
    have h : ‖der f e0 x+der g e1 x‖ ≤ C :=
      (norm_add_le _ _).trans (add_le_add (db hf _ _) (db hg _ _))
    have k : ‖der g e0 x-der f e1 x‖ ≤ D :=
      (norm_sub_le _ _).trans (add_le_add (db hg _ _) (db hf _ _))
    rw [Real.norm_eq_abs] at h k
    exact add_le_add (sq_le_sq.mpr (h.trans (le_abs_self _))) (sq_le_sq.mpr (k.trans (le_abs_self _)))
  exact Integrable.piecewise (s := {x | X (J f g x) ≤ 1})
    (measurableSet_le (pm.add rm) measurable_const).nullMeasurableSet (detI hf hg).integrableOn
    ((pi.const_mul 2).sub (integrable_const 1)).integrableOn
theorem rowBound (A : Mat) : ‖row A 0‖ ≤ X A := by
  let b := pair (A 0 0+A 1 1) (A 0 1-A 1 0)
  let d := pair (A 0 0-A 1 1) (A 0 1+A 1 0)
  have h : b+d = (2:ℝ) • row A 0 := by
    ext i;fin_cases i <;> simp [b,d,row,pair] <;> ring
  have n := norm_add_le b d
  rw [h,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at n
  have eb : ‖b‖ = 2*P A := by
    have a := nsq b
    change ‖b‖^2 = (A 0 0+A 1 1)^2+(A 0 1-A 1 0)^2 at a
    have : 0 ≤ P A := by unfold P;positivity
    nlinarith [(squares A).1,norm_nonneg b]
  have ed : ‖d‖ = 2*R A := by
    have a := nsq d
    change ‖d‖^2 = (A 0 0-A 1 1)^2+(A 0 1+A 1 0)^2 at a
    have : 0 ≤ R A := by unfold R;positivity
    nlinarith [(squares A).2,norm_nonneg d]
  unfold X;linarith

theorem support (A : Mat) (z : Plane)
    (h : (z = row A 0 ∧ ‖z‖ ≤ 1) ∨ ‖z‖ = 1) : Morrey.g A (z 0) (z 1) ≤ L A := by
  rcases h with ⟨rfl,h⟩|h
  · have b : (A 0 0)^2+(A 0 1)^2 ≤ 1 := by
      change (row A 0 0)^2+(row A 0 1)^2 ≤ 1
      rw [← nsq]; nlinarith [norm_nonneg (row A 0)]
    exact ((A1 A).2.2 b).1.le.trans ((A1 A).2.2 b).2
  · apply (A1 A).2.1
    rw [← nsq,h];norm_num
theorem lower (w f g : Plane → ℝ) (x : Plane)
    (h : (grad w x = grad f x ∧ ‖grad w x‖ ≤ 1) ∨ ‖grad w x‖ = 1) :
    (J w g x).det + gain w f x ≤ L (J f g x) := by
  have eq : row (J f g x) 0 = grad f x := by
    ext i; fin_cases i
    · exact (coords f x).1.symm
    · exact (coords f x).2.symm
  have s := support (J f g x) (grad w x) (by rw [eq];exact h)
  refine le_trans (le_of_eq ?_) s
  rw [dJ,gainEq,Morrey.g,(coords w x).1,(coords w x).2]
  change _ = der w e0 x*der g e1 x-der w e1 x*der g e0 x+
    der w e0 x*(der f e0 x-der w e0 x)+der w e1 x*(der f e1 x-der w e1 x)
  unfold gainDir;ring
theorem inside (A : Mat) (ha : X A ≤ 1) (hf : LipschitzWith K f) (hg : LipschitzWith M g)
    (hp : Per f) (hq : Per g) :
    L A ≤ ∫ x, L (J (W (row A 0) f) (W (row A 1) g) x) ∂μ := by
  obtain ⟨ζ,hζ,hz,hw,hi,hii⟩ := A2 _ ((rowBound A).trans ha) f hf hp
  have hu := affineLip (row A 0) hf
  have hv := affineLip (row A 1) hg
  have s := integral_mono_ae (plusI (detI hw hv) (gainInt hw hu)) (LI hu hv)
    ((ae_restrict_of_ae hi).mono fun x h => lower _ _ _ x h)
  rw [integral_add (detI hw hv) (gainInt hw hu),detMean A hz hg hζ hq] at s
  rw [L,ite_eq_left ha]
  exact (le_add_of_nonneg_right hii).trans s
theorem unitSupport (A : Mat) : ∃ z w : ℝ, z^2+w^2=1 ∧ Morrey.g A z w = 2*P A-1 := by
  let b := A 0 0+A 1 1
  let c := A 0 1-A 1 0
  let r := 2*P A
  have h : b^2+c^2=r^2 := by unfold b c r; nlinarith only [(squares A).1]
  have eq (z w : ℝ) : Morrey.g A z w = z*b+w*c-(z^2+w^2) := by unfold Morrey.g b c;ring
  by_cases hr : r = 0
  · refine ⟨1,0,by norm_num,?_⟩
    rw [eq]
    change _ = r-1
    nlinarith [sq_nonneg c]
  · have u : (b/r)^2+(c/r)^2=1 := by field_simp; nlinarith
    refine ⟨b/r,c/r,u,?_⟩
    rw [eq,u]
    change _ = r-1
    field_simp; nlinarith
def lin (f g : Plane → ℝ) (z w : ℝ) (x : Plane) :=
  z * (der f e0 x + der g e1 x) + w * (der f e1 x - der g e0 x) - (z^2+w^2)
theorem linEq (f g : Plane → ℝ) (z w : ℝ) (x : Plane) :
    lin f g z w x = Morrey.g (J f g x) z w := by
  unfold lin Morrey.g
  change _ = z * der g e1 x-w*der g e0 x+z*(der f e0 x-z)+w*(der f e1 x-w)
  ring
theorem minusI (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg
theorem linI (hf : LipschitzWith K f) (hg : LipschitzWith M g) (z w : ℝ) :
    Integrable (lin f g z w) μ := minusI (plusI ((plusI (di hf _) (di hg _)).const_mul z)
      ((minusI (di hf _) (di hg _)).const_mul w)) (integrable_const _)
theorem linMean (A : Mat) (hf : LipschitzWith K f) (hg : LipschitzWith M g)
    (hp : Per f) (hq : Per g) (z w : ℝ) :
    (∫ x, lin (W (row A 0) f) (W (row A 1) g) z w x ∂μ) = Morrey.g A z w := by
  have a := affineLip (row A 0) hf
  have b := affineLip (row A 1) hg
  have i := (plusI (di a e0) (di b e1)).const_mul z
  have j := (minusI (di a e1) (di b e0)).const_mul w
  unfold lin
  rw [integral_sub (plusI i j) (integrable_const _),integral_add i j,
    integral_const_mul,integral_const_mul,integral_add (di a _) (di b _),
    integral_sub (di a _) (di b _),mass,
    linearMean _ _ hf hp,linearMean _ _ hg hq,linearMean _ _ hf hp,linearMean _ _ hg hq]
  simp [Morrey.g,dot,row,pair,e0,e1];ring
theorem QCrows (A : Mat) (hf : LipschitzWith K f) (hg : LipschitzWith M g)
    (hp : Per f) (hq : Per g) :
    L A ≤ ∫ x, L (J (W (row A 0) f) (W (row A 1) g) x) ∂μ := by
  by_cases h : X A ≤ 1
  · exact inside A h hf hg hp hq
  obtain ⟨z,w,u,e⟩ := unitSupport A
  have a := affineLip (row A 0) hf
  have b := affineLip (row A 1) hg
  refine le_trans (le_of_eq ?_) (integral_mono (linI a b z w) (LI a b) ?_)
  · rw [linMean A hf hg hp hq,e,L,ite_eq_right h]
  · intro x
    rw [linEq]
    exact (A1 _).2.1 z w u
#print axioms dJ
#print axioms detI
#print axioms detMean
#print axioms Jp
#print axioms Jr
#print axioms LI
#print axioms rowBound
#print axioms support
#print axioms lower
#print axioms inside
#print axioms unitSupport
#print axioms linEq
#print axioms minusI
#print axioms linI
#print axioms linMean
#print axioms QCrows
