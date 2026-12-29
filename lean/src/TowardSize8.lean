import TowardAbsorb8
noncomputable section
namespace Morrey

theorem towardSize8 {a d u x M N C Λ η : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hn : 1 ≤ N) (hm : 0 < M) (hM : M ≤ N)
    (cp : 0 < C) (lp : 0 < Λ) (ep : 0 < η) (eh : η ≤ 1)
    (rad : d ≤ C*u/Λ) (angle : x ≤ η*u) (bin : u ≤ 2*a)
    (large : 64*N*C ≤ Λ) :
    32*N*d ≤ a ∧ 16*(M*d^2) ≤ a^2 ∧ M*(d*x) ≤ a^2/8 ∧ x ≤ 2*η*a := by
  have np : 0 < N := by linarith
  have h : 32*N*d ≤ a := by
    apply le_of_mul_le_mul_right _ lp
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ lp).mp rad) np.le,
      mul_le_mul_of_nonneg_left bin (mul_nonneg np.le cp.le),
      mul_le_mul_of_nonneg_right large ha.le]
  have u₁ : 32*M*d ≤ a := by nlinarith
  have x₁ : x ≤ 2*η*a := by linarith [mul_le_mul_of_nonneg_left bin ep.le]
  have x₂ : x ≤ 2*a := by nlinarith
  refine ⟨h,?_,?_,x₁⟩
  · have da : d ≤ a := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right u₁ hd.le,
      mul_le_mul_of_nonneg_left da ha.le,show 0 ≤ M*d^2 by positivity]
  · linarith only [mul_le_mul_of_nonneg_left x₂ (mul_nonneg hm.le hd.le),
      mul_le_mul_of_nonneg_right u₁ ha.le,sq_nonneg a]
#print axioms towardSize8
