import ScaleMass8
open Set MeasureTheory
noncomputable section
namespace Morrey

theorem hitBounds8 {b g w d : ℝ} {i j : ℕ} (h : b ≤ g)
    (a : b ∈ bin8 j) (t : g ∈ bin8 i) (e : |b-w*d| ≤ w*d/10) :
    i ≤ j ∧ dy8 j ≤ 3*(w*d) ∧ w*d ≤ 2*dy8 j ∧ dy8 i ≤ 2*g ∧ g ≤ dy8 i := by
  have hb : dy8 j/2 < b := by simpa [dy8,pow_succ,div_eq_mul_inv] using a.1
  have hg : dy8 i/2 < g := by simpa [dy8,pow_succ,div_eq_mul_inv] using t.1
  have p : 0 < dy8 j := by unfold dy8; positivity
  obtain ⟨l,r⟩ := abs_le.mp e
  refine ⟨?_,by linarith,by linarith [a.2],by linarith,t.2⟩
  by_contra! q
  have z : dy8 i ≤ dy8 (j+1) :=
    (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)).2 q
  exact (not_lt.mpr (h.trans (t.2.trans z))) a.1
#print axioms hitBounds8

theorem hitRatio8 {x y : ℕ} {d d' w ω : ℝ} (xy : x ≤ y)
    (a : dy8 x ≤ 3*(w*d)) (b : w*d' ≤ 2*dy8 y) (hw : 0 < w)
    (ho : 6*dy8 (y-x) ≤ ω) :
    d' ≤ 6*dy8 (y-x)*d ∧ d' ≤ ω*d := by
  have h : dy8 y = dy8 (y-x)*dy8 x := by
    unfold dy8
    rw [← pow_add, Nat.sub_add_cancel xy]
  have p : 0 < dy8 x := by unfold dy8; positivity
  have q : 0 < dy8 (y-x) := by unfold dy8; positivity
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ w*d) hw
  have v : d' ≤ 6*dy8 (y-x)*d := by
    apply le_of_mul_le_mul_left _ hw
    rw [h] at b
    nlinarith only [b,mul_le_mul_of_nonneg_left a q.le]
  exact ⟨v,v.trans (mul_le_mul_of_nonneg_right ho hd)⟩
#print axioms hitRatio8

theorem hitCube8 {x y i : ℕ} {g g' d d' a : ℝ} (xy : x ≤ y) (ha : 0 < a)
    (h : dy8 x ≤ 2*g) (h' : g' ≤ dy8 i) (p : 0 < d) (q : 0 ≤ d')
    (e : d' ≤ 6*dy8 (y-x)*d) (v : a*g*d^2 < g'*d'^2) :
    dy8 y / dy8 i ≤ (72/a) * dy8 (y-x)^3 := by
  have u : 0 < dy8 i := by unfold dy8; positivity
  have r : 0 < dy8 (y-x) := by unfold dy8; positivity
  have b : a*dy8 x*d^2 ≤ 72*dy8 i*dy8 (y-x)^2*d^2 := by
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q e 2) u.le
    nlinarith only [z,v,mul_le_mul_of_nonneg_right h' (sq_nonneg d'),
      mul_le_mul_of_nonneg_right h (show 0 ≤ a*d^2 by positivity)]
  have l := le_of_mul_le_mul_right b (pow_pos p 2)
  have eq : dy8 y = dy8 (y-x)*dy8 x := by
    unfold dy8
    rw [← pow_add,Nat.sub_add_cancel xy]
  rw [eq,div_le_iff₀ u,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha]
  nlinarith only [mul_le_mul_of_nonneg_left l r.le]
#print axioms hitCube8
