import EightSets
noncomputable section
namespace Morrey

set_option maxHeartbeats 2000000 in
theorem towardAbsorb8 {d a Δ G D N L c E η : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hΔ : 0 ≤ Δ) (hn : 1 ≤ N)
    (hc : c ≤ N) (small : 32*N*d ≤ a) (len : a ≤ N*L)
    (size : d/2 ≤ D) (le : D ≤ d)
    (tiny : 1024*N^2*η ≤ 1)
    (shift : Δ ≤ 4*η*d*a) (eps : 32*E ≤ a^2*d)
    (grad : G ≤ 3*N*a)
    (test : a^2*D/4 ≤ E+G*Δ+c*(Δ^2/(2*(L-D)))) : False := by
  have np : 0 < N := by linarith
  have nd := mul_le_mul_of_nonneg_right hn hd.le
  have dist : a ≤ N*(2*(L-D)) := by
    nlinarith only [small,len,mul_le_mul_of_nonneg_left le np.le,nd,hd]
  have pos : 0 < 2*(L-D) := pos_of_mul_pos_right (ha.trans_le dist) np.le
  have s : 256*N^2*Δ ≤ d*a := by
    linarith only [mul_le_mul_of_nonneg_left shift (sq_nonneg N),
      mul_le_mul_of_nonneg_right tiny (mul_nonneg hd.le ha.le)]
  have r : 256*N*Δ ≤ d*a := by nlinarith [mul_le_mul_of_nonneg_right (show N ≤ N^2 by nlinarith) hΔ]
  have grad' : 256*(G*Δ) ≤ 3*a^2*d := by
    linarith only [mul_le_mul_of_nonneg_right grad hΔ,mul_le_mul_of_nonneg_left r ha.le]
  have h : c*(Δ^2/(2*(L-D))) ≤ a*Δ := by
    rw [← mul_div_assoc,div_le_iff₀ pos]
    apply le_of_mul_le_mul_left _ np
    have t : N^2*Δ ≤ a^2 := by
      nlinarith only [s,mul_le_mul_of_nonneg_right (show d ≤ a by linarith) ha.le,
        show 0 ≤ N^2*Δ by positivity]
    linarith only [mul_le_mul_of_nonneg_right dist (show 0 ≤ a*Δ by positivity),
      mul_le_mul_of_nonneg_right t hΔ,
      mul_le_mul_of_nonneg_right hc (show 0 ≤ N*Δ^2 by positivity)]
  have u : 256*Δ ≤ d*a := by nlinarith
  linarith only [test,grad',eps,h,mul_le_mul_of_nonneg_left size (sq_nonneg a),
    mul_le_mul_of_nonneg_right u ha.le,show 0 < a^2*d by positivity]
#print axioms towardAbsorb8

theorem towardBudget8 {d a b ε R C C₀ : ℝ} (hd : 0 < d)
    (he : 0 < ε) (hC : 0 < C) (h₀ : 0 < C₀) (big : 64*R*C ≤ C₀^2)
    (thin : C₀*Real.sqrt ε < b) (fit : b ≤ 2*C*d) (g : b ≤ a^2) :
    32*(ε*R) ≤ a^2*d := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ C₀*Real.sqrt ε) thin.le 2
  rw [mul_pow,Real.sq_sqrt he.le] at h
  have l := mul_le_mul g fit (le_trans (by positivity) thin.le) (sq_nonneg a)
  apply le_of_mul_le_mul_left _ hC
  linarith only [h,l,mul_le_mul_of_nonneg_right big he.le]
#print axioms towardBudget8
