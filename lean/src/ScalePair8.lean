import ScaleSum8
open Set
noncomputable section
namespace Morrey

theorem sumAway8 (J : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ B > (0 : ℝ), ∀ S : Set (ℕ × ℕ), (∀ x ∈ S, x.1 ≤ x.2) →
    (∀ x ∈ S, ∀ y ∈ S, x.2+J ≤ y.2 →
      dy8 x.2 ^ 2 ≤ D * dy8 x.1 * dy8 y.1) →
    Summable (fun x : S => dy8 x.val.2 / dy8 x.val.1) ∧
    (∑' x : S, dy8 x.val.2 / dy8 x.val.1) ≤ B := by
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hD) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨B,hB,g⟩ := scaleSum8 (J+M)
  refine ⟨B,hB,fun S hs h => g S hs ?_⟩
  intro x hx y hy eq
  by_cases H : x.2+J ≤ y.2
  · rw [← one_div] at hM
    have hm := (lt_div_iff₀ hD).mp hM
    have q : dy8 (M+(x.2+x.2)) ≤ dy8 (x.1+y.1) := by
      rw [dy8, pow_add, pow_add, ← sq, dy8, pow_add]
      have a := mul_le_mul_of_nonneg_left (h x hx y hy H) (by unfold dy8; positivity : 0 ≤ dy8 M)
      unfold dy8 at a
      nlinarith only [a, mul_le_mul_of_nonneg_right hm.le
        (by positivity : 0 ≤ (1/2:ℝ)^x.1*(1/2:ℝ)^y.1)]
    have r := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)).mp q
    have := hs x hx
    have := hs y hy
    omega
  · omega
#print axioms sumAway8

theorem sumToward8 (J : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ B > (0 : ℝ), ∀ S : Set (ℕ × ℕ), (∀ x ∈ S, x.1 ≤ x.2) →
    (∀ x ∈ S, ∀ y ∈ S, x.2+J ≤ y.2 →
      dy8 y.2 / dy8 y.1 ≤ D * dy8 (y.2-x.2)^3) →
    Summable (fun x : S => dy8 x.val.2 / dy8 x.val.1) ∧
    (∑' x : S, dy8 x.val.2 / dy8 x.val.1) ≤ B := by
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hD) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨B,hB,g⟩ := scaleSum8 (J+M)
  refine ⟨B,hB,fun S hs h => g S hs ?_⟩
  intro x hx y hy eq
  by_cases H : x.2+J ≤ y.2
  · rw [← one_div] at hM
    have hm := (lt_div_iff₀ hD).mp hM
    have q : dy8 (M+(y.2-y.1)) ≤ dy8 ((y.2-x.2)*3) := by
      rw [dy8, pow_add, pow_sub₀ _ (by norm_num) (hs y hy), ← div_eq_mul_inv, dy8, pow_mul]
      have a := mul_le_mul_of_nonneg_left (h x hx y hy H) (by unfold dy8; positivity : 0 ≤ dy8 M)
      unfold dy8 at a
      nlinarith only [a, mul_le_mul_of_nonneg_right hm.le
        (by positivity : 0 ≤ ((1/2:ℝ)^(y.2-x.2))^3)]
    have r := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)).mp q
    omega
  · omega
#print axioms sumToward8
