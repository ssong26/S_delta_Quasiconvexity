import EReg
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {k : NNReal} {A : Mat} {c : ℝ}
theorem lossBound (c : ℝ) (F : Mat) (hx : X F ≤ c) :
    0 ≤ -Gc c F ∧ -Gc c F ≤ 2*c*(c-X F) := by
  rw [gcEq,cost]
  have l : 0 ≤ Y F+c := by unfold X at hx;unfold Y;linarith [(nn F).1]
  constructor
  · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) l)
  · nlinarith [mul_le_mul_of_nonneg_left ((YleX F).trans hx) (sub_nonneg.mpr hx)]

theorem layerSlope (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hs : ContDiff ℝ 1 u) (hc : 1 < c)
    (thm4 : ∃ r > 0, ∃ B : ℝ, ∃ δ > 0, ∀ y ∈ Icc (c-r) (c+r), ∀ K,
      allowed u y K → (∀ p ∈ K, X (jacobian u p) ≤ y) →
      ∀ ε : ℝ, 0 < ε → ε < δ → lossK u y K (trimK u K (y-ε)) ≤ B*ε) :
    localA (rate u) c := by
  obtain ⟨r,hr,B,δ,hδ,h⟩ := thm4
  let s := min r ((c-1)/2)
  have small : 1 < c-s := by
    have : s ≤ (c-1)/2 := min_le_right _ _
    linarith
  have sr : s ≤ r := min_le_left _ _
  refine ⟨s,lt_min hr (by linarith),|B|+1,min δ 1,lt_min hδ one_pos,?_⟩
  intro y hy ε he l lb
  have a : 1 < y-ε := small.trans_le lb
  have b : 1 < y := by linarith
  obtain ⟨K,hk,e,m⟩ := bestRegular hu ha hp hs b
  have ok := trimAllowed hu.continuous hp hk.1 hk.2.1 (y-ε)
  have d := dropEstimate hu ha hp b hk he ok (fun _ h => h.1)
  rw [e] at d
  have w := h y ⟨by linarith [hy.1],by linarith [hy.2]⟩ K hk m ε he (lt_min_iff.mp l).1
  unfold rate
  rw [le_div_iff₀ (show 0 < y-ε by linarith)]
  have eq : (1-ε/y)*bestH u y = bestH u y/y*(y-ε) := by
    have : y ≠ 0 := by linarith
    field_simp
  rw [eq] at d
  have p : 0 ≤ (|B|+1)*ε := by positivity
  nlinarith [mul_nonneg he.le (gainNN hu ha hp b hk),
    mul_le_mul_of_nonneg_right (le_abs_self B) he.le,
    mul_le_mul_of_nonneg_left a.le p,(lt_min_iff.mp l).2]
#print axioms lossBound
#print axioms layerSlope
