import EightSets
noncomputable section
namespace Morrey

theorem awayProduct8 {a b v N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hn : 1 ≤ N) (low : v ≤ a^2) (h : v ≤ N*(a*b+b^2)) :
    v^2 ≤ 4*N^2*a^2*b^2 := by
  by_cases k : v ≤ 2*N*(a*b)
  · exact (pow_le_pow_left₀ hv k 2).trans_eq (by ring)
  · have t : v ≤ 2*N*b^2 := by linarith
    have l := mul_le_mul low t hv (sq_nonneg a)
    nlinarith only [l,mul_le_mul_of_nonneg_right (show 2*N ≤ 4*N^2 by nlinarith)
      (show 0 ≤ a^2*b^2 by positivity)]
#print axioms awayProduct8

set_option maxHeartbeats 2000000 in
theorem awayAbsorb8 {w d D a b Δ N E G H : ℝ} (hw : 0 < w) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 1 ≤ N) (hΔ : 0 ≤ Δ)
    (size : d/2 ≤ D) (shift : Δ ≤ N*d*(a+b))
    (small : 256*N^2*(a+b) ≤ w)
    (eps : 64*E ≤ w*d^2) (grad : G ≤ N*(b+d)) (curv : H*w ≤ N)
    (test : w*D^2/4 ≤ E + G*Δ + H*Δ^2) :
    w*d ≤ 64*N^2*(a*b+b^2) := by
  have np : 0 < N := by linarith
  have step : 256*N*Δ ≤ w*d := by
    nlinarith only [mul_le_mul_of_nonneg_left shift np.le,mul_le_mul_of_nonneg_right small hd.le]
  have e : H*Δ^2 ≤ N*d*Δ := by
    have x : Δ ≤ w*d := by nlinarith
    have t := mul_le_mul_of_nonneg_right curv (sq_nonneg Δ)
    apply le_of_mul_le_mul_right _ hw
    nlinarith only [t,mul_le_mul_of_nonneg_left x (show 0 ≤ N*Δ by positivity)]
  have q : w*d^2/16 ≤ w*D^2/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hd).le size 2) hw.le]
  apply le_of_mul_le_mul_right _ hd
  linarith only [q,test,e,eps,mul_le_mul_of_nonneg_right grad hΔ,
    mul_le_mul_of_nonneg_right step hd.le,
    mul_le_mul_of_nonneg_left shift (show 0 ≤ N*b by positivity),
    show 0 < w*d^2 by positivity]
#print axioms awayAbsorb8
