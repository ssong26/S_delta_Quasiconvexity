import JFrame
open scoped RealInnerProductSpace
open Set MeasureTheory
noncomputable section
namespace Morrey

theorem endAction (u : Plane → Plane) (x : Plane) :
    action (jacobian u x) = fderiv ℝ u x := by
  apply ContinuousLinearMap.ext
  intro z
  have e : z 0 • e0 + z 1 • e1 = z := by
    ext i;fin_cases i <;> simp [e0,e1,pair]
  conv => rhs;rw [← e]
  rw [map_add,map_smul,map_smul]
  ext i
  fin_cases i <;> simp [action,pair,jacobian] <;> ring

theorem ratioArea {A : Mat} {t b w : Plane} {c : ℝ} (ht : ‖t‖ = 1)
    (pos : 0 < c - endFrame A t b 0 0)
    (tan : c * ⟪t,w⟫ = ⟪b,action A w⟫) :
    endRatio c (endFrame A t b) * areaSign 0 t w = areaSign 0 b (action A w) := by
  have l : ⟪t,w⟫ • t + areaSign 0 t w • quarter t = w := by
    have h := nsq t
    rw [ht,one_pow] at h
    ext i
    fin_cases i <;> simp [dot,areaSign,quarter,pair] <;>
      first | linear_combination -(w 0)*h | linear_combination -(w 1)*h
  have e : action A w = ⟪t,w⟫ • action A t + areaSign 0 t w • action A (quarter t) := by
    rw [← map_smul,← map_smul,← map_add,l]
  rw [e,inner_add_right,real_inner_smul_right,real_inner_smul_right] at tan
  change 0 < c - ⟪b, action A t⟫ at pos
  have a : areaSign 0 b (action A w) = ⟪t,w⟫ * areaSign 0 b (action A t) +
      areaSign 0 t w * areaSign 0 b (action A (quarter t)) := by
    rw [e]; simp [areaSign]; ring
  rw [a]
  change (areaSign 0 b (action A (quarter t)) + ⟪b,action A (quarter t)⟫ *
    areaSign 0 b (action A t) / (c - ⟪b,action A t⟫)) * _ = _
  field_simp
  linear_combination -(areaSign 0 b (action A t))*tan

theorem slackLinear {u : Plane → Plane} {p q : Plane} {c : ℝ}
    (hs : ContDiff ℝ 1 u) (n : p ≠ q) (l : u p ≠ u q) (w : Plane) :
    fderiv ℝ (fun x => slack u c x q) p w =
      c*⟪rayDir p q,w⟫ - ⟪rayDir (u p) (u q), fderiv ℝ u p w⟫ := by
  have a : DifferentiableAt ℝ (fun x => dist x q) p :=
    differentiableAt_id.dist ℝ (differentiableAt_const q) n
  have b : DifferentiableAt ℝ (fun x => dist x (u q)) (u p) :=
    differentiableAt_id.dist ℝ (differentiableAt_const (u q)) l
  have d := a.hasFDerivAt
  have f := b.hasFDerivAt
  rw [distDerivative n] at d
  rw [distDerivative l] at f
  exact DFunLike.congr_fun ((d.const_mul c).sub
    (f.comp p (hs.differentiable one_ne_zero p).hasFDerivAt)).fderiv w

#print axioms endAction
#print axioms ratioArea
#print axioms slackLinear
