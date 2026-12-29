import C
open MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem psd2 (a b d : ℝ) :
    (∀ x y : ℝ, 0 ≤ a*x^2 + 2*b*x*y + d*y^2) ↔
    0 ≤ a+d ∧ 0 ≤ a*d-b^2 := by
  constructor
  · intro h
    have ha : 0 ≤ a := by simpa using h 1 0
    have hd : 0 ≤ d := by simpa using h 0 1
    refine ⟨add_nonneg ha hd,?_⟩
    rcases ha.eq_or_lt with e|p
    · subst a
      nlinarith [h (d+1) (-b),mul_nonneg hd (sq_nonneg b)]
    · exact nonneg_of_mul_nonneg_right (by nlinarith [h (-b) a] : 0 ≤ a*(a*d-b^2)) p
  · rintro ⟨ht,he⟩ x y
    have ha : 0 ≤ a := by
      by_contra! h
      nlinarith [mul_neg_of_neg_of_pos h (show 0 < d by linarith),sq_nonneg b]
    rcases ha.eq_or_lt with e|p
    · subst a
      have : b = 0 := by nlinarith
      subst b
      nlinarith [mul_nonneg (show 0 ≤ d by linarith) (sq_nonneg y)]
    · apply nonneg_of_mul_nonneg_right _ p
      nlinarith [sq_nonneg (a*x+b*y),mul_nonneg he (sq_nonneg y)]

def action (A : Mat) : Op :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pair (A 0 0*x 0 + A 0 1*x 1) (A 1 0*x 0 + A 1 1*x 1)
      map_add' := by intro x y;ext i;fin_cases i <;> simp [pair] <;> ring
      map_smul' := by intro r x;ext i;fin_cases i <;> simp [pair] <;> ring }

theorem actionSq (A : Mat) (z : Plane) :
    ‖action A z‖^2 = (A 0 0*z 0 + A 0 1*z 1)^2 + (A 1 0*z 0 + A 1 1*z 1)^2 :=
  nsq (action A z)

theorem spectral (A : Mat) (c : ℝ) (hc : 0 ≤ c) :
    (∀ z, ‖action A z‖ ≤ c * ‖z‖) ↔ X A ≤ c := by
  let a := c^2 - (A 0 0)^2 - (A 1 0)^2
  let b := -(A 0 0*A 0 1 + A 1 0*A 1 1)
  let d := c^2 - (A 0 1)^2 - (A 1 1)^2
  have q (z : Plane) : ‖action A z‖ ≤ c*‖z‖ ↔
      0 ≤ a*(z 0)^2 + 2*b*z 0*z 1 + d*(z 1)^2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)),actionSq,mul_pow,nsq]
    unfold a b d
    constructor <;> intro h <;> linarith
  have e : (∀ z, ‖action A z‖ ≤ c*‖z‖) ↔ 0 ≤ a+d ∧ 0 ≤ a*d-b^2 := by
    rw [← psd2]
    exact ⟨fun h x y => (q (pair x y)).mp (h _),fun h z => (q z).mpr (h _ _)⟩
  have tr : a+d = (c^2-X A^2)+(c^2-Y A^2) := by
    unfold a d X Y
    nlinarith only [(squares A).1,(squares A).2]
  have xy : X A * Y A = A.det := by rw [detPR,X,Y];ring
  have det : a*d-b^2 = (c^2-X A^2)*(c^2-Y A^2) := by
    calc
      _ = c^2*(a+d)-c^4 + A.det^2 := by unfold a b d;rw [Matrix.det_fin_two];ring
      _ = _ := by rw [tr,← xy];ring
  rw [e,tr,det]
  have y : Y A^2 ≤ X A^2 := by unfold X Y;nlinarith [mul_nonneg (nn A).1 (nn A).2]
  have x : 0 ≤ X A := add_nonneg (nn A).1 (nn A).2
  rw [← sq_le_sq₀ x hc]
  constructor
  · rintro ⟨t,h⟩
    by_contra! n
    exact (not_lt.mpr h) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  · intro h
    exact ⟨by linarith,mul_nonneg (by linarith) (by linarith)⟩
#print axioms psd2
#print axioms actionSq
#print axioms spectral

