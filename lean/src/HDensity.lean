import HBase
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem opArea (B : Op) : B.det = areaSign 0 (B e0) (B e1) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h0 : b 0 = e0 := by
    ext i
    fin_cases i <;> simp [b,EuclideanSpace.basisFun_toBasis,PiLp.basisFun_apply,e0,pair]
  have h1 : b 1 = e1 := by
    ext i
    fin_cases i <;> simp [b,EuclideanSpace.basisFun_toBasis,PiLp.basisFun_apply,e1,pair]
  change LinearMap.det B.toLinearMap = _
  rw [← LinearMap.det_toMatrix b,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,h0,h1,ContinuousLinearMap.coe_coe]
  simp only [areaSign,PiLp.zero_apply,sub_zero]
  rw [mul_comm ((B e0) 1)]
  rfl

theorem jacArea (v : Plane → Plane) (p t w : Plane) :
    areaSign 0 (fderiv ℝ v p t) (fderiv ℝ v p w) =
      (jacobian v p).det * areaSign 0 t w := by
  have exp (x : Plane) : fderiv ℝ v p x =
      x 0 • fderiv ℝ v p e0 + x 1 • fderiv ℝ v p e1 := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [e0,e1,pair]
  rw [exp t,exp w]
  simp [areaSign,jacobian,Matrix.det_fin_two]
  ring

theorem densityAt {v : Plane → Plane} {p t b w z : Plane} {c : ℝ} {B : Op}
    (hc : 0 < c) (ht : fderiv ℝ v p t = c • b) (hw : fderiv ℝ v p w = z)
    (dw : B e0 = w) (dt : B e1 = t) :
    |B.det| * (c + (jacobian v p).det/c) =
      c*|areaSign 0 t w| + (if 0 ≤ areaSign 0 t w then areaSign 0 b z else -areaSign 0 b z) := by
  have a := jacArea v p t w
  rw [ht,hw] at a
  have j : c * areaSign 0 b z = (jacobian v p).det * areaSign 0 t w := by
    rw [← a];simp [areaSign];ring
  have l : areaSign 0 w t = -areaSign 0 t w := by unfold areaSign;ring
  rw [opArea,dw,dt,l,abs_neg]
  have f : areaSign 0 b z = areaSign 0 t w * ((jacobian v p).det/c) := by
    rw [← mul_div_assoc,eq_div_iff hc.ne'];linarith
  rw [f]
  split_ifs with h
  · rw [abs_of_nonneg h];ring
  · rw [abs_of_neg (lt_of_not_ge h)];ring
#print axioms opArea
#print axioms jacArea
#print axioms densityAt


def radialMass (c : ℝ) (t b l d k h : Plane) (r : ℝ) :=
  c * |areaSign 0 t (l + r • d)| +
    (if 0 ≤ areaSign 0 t l then areaSign 0 b (k + (c*r) • h)
      else -areaSign 0 b (k + (c*r) • h))

theorem radialAffine (c : ℝ) (t b l d k h : Plane) (a z : ℝ)
    (sign : ∀ r ∈ Icc (-a) z, if 0 ≤ areaSign 0 t l then
      0 ≤ areaSign 0 t (l + r • d) else areaSign 0 t (l + r • d) ≤ 0) :
    ∃ m n : ℝ, ∀ r ∈ Icc (-a) z, radialMass c t b l d k h r = m + n*r := by
  by_cases j : 0 ≤ areaSign 0 t l
  · refine ⟨c*areaSign 0 t l + areaSign 0 b k,c*areaSign 0 t d + c*areaSign 0 b h,?_⟩
    intro r hr
    have s := sign r hr
    rw [ite_eq_left j] at s
    rw [radialMass,ite_eq_left j,abs_of_nonneg s]
    simp [areaSign];ring
  · refine ⟨-c*areaSign 0 t l - areaSign 0 b k,-c*areaSign 0 t d - c*areaSign 0 b h,?_⟩
    intro r hr
    have s := sign r hr
    rw [ite_eq_right j] at s
    rw [radialMass,ite_eq_right j,abs_of_nonpos s]
    simp [areaSign];ring

theorem radialGain (c : ℝ) (t b l d k h : Plane) {a z : ℝ} (az : -a ≤ z)
    (sign : ∀ r ∈ Icc (-a) z, if 0 ≤ areaSign 0 t l then
      0 ≤ areaSign 0 t (l + r • d) else areaSign 0 t (l + r • d) ≤ 0) :
    (∫ r in Ioo (-a) z, radialMass c t b l d k h r) =
      (a+z)/2 * (radialMass c t b l d k h (-a) + radialMass c t b l d k h z) := by
  obtain ⟨m,n,f⟩ := radialAffine c t b l d k h a z sign
  rw [f _ (left_mem_Icc.mpr az),f _ (right_mem_Icc.mpr az),← affineGain,
    intervalIntegral.integral_of_le az,setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => f r (Ioc_subset_Icc_self hr)
#print axioms radialAffine
#print axioms radialGain


