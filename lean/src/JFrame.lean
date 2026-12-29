import JPosition
import GTangent
open scoped RealInnerProductSpace
open Set MeasureTheory
noncomputable section
namespace Morrey

def quarter (x : Plane) := pair (-x 1) (x 0)
def endFrame (A : Mat) (t b : Plane) : Mat :=
  !![⟪b,action A t⟫,⟪b,action A (quarter t)⟫;
     areaSign 0 b (action A t),areaSign 0 b (action A (quarter t))]

set_option maxHeartbeats 3000000 in
theorem frameGc (A : Mat) (c : ℝ) {t b : Plane} (ht : ‖t‖ = 1) (hb : ‖b‖ = 1) :
    Gc c (endFrame A t b) = Gc c A := by
  have f : (t 0^2+t 1^2)*(b 0^2+b 1^2) = 1 := by
    rw [← nsq,← nsq,ht,hb]; norm_num
  have ex (x : Plane) : action A x =
      pair (A 0 0*x 0 + A 0 1*x 1) (A 1 0*x 0 + A 1 1*x 1) := rfl
  have h : (endFrame A t b).det = A.det := by
    calc
      _ = A.det * ((t 0^2+t 1^2)*(b 0^2+b 1^2)) := by
        simp [Matrix.det_fin_two,endFrame,dot,areaSign,ex,quarter,pair]
        <;> ring
      _ = _ := by rw [f,mul_one]
  have g : R (endFrame A t b) = R A := by
    unfold R
    congr 2
    conv_rhs => rw [← mul_one ((_ - _)^2 + (_ + _)^2), ← f]
    simp [endFrame,dot,areaSign,ex,quarter,pair]
    <;> ring
  unfold Gc
  rw [h,g]

def endRatio (c : ℝ) (F : Mat) := F 1 1 + F 0 1 * F 1 0 / (c-F 0 0)

theorem ratioCost {c : ℝ} {F : Mat} (h : 0 < c-F 0 0) :
    tangentCost c F = (c-F 0 0)*(endRatio c F+c) := by
  unfold tangentCost endRatio
  field_simp
  <;> ring

theorem tangentArea (H : Plane →L[ℝ] ℝ) {t e w : Plane} (hw : H w = 0)
    (he : 0 < H e) (ht : 0 < H t) :
    H t / H e * |areaSign 0 e w| = |areaSign 0 t w| := by
  have v : areaSign 0 e w • t - areaSign 0 t w • e = areaSign 0 e t • w := by
    ext i
    fin_cases i <;> simp [areaSign] <;> ring
  have l := congrArg H v
  simp only [map_sub,map_smul,smul_eq_mul,hw,mul_zero,sub_eq_zero] at l
  rw [← abs_of_pos (div_pos ht he), ← abs_mul]
  congr 1
  rw [div_mul_eq_mul_div,div_eq_iff he.ne',mul_comm,l]

#print axioms frameGc
#print axioms ratioCost
#print axioms tangentArea
