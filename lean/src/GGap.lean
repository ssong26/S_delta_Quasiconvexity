import FTrace
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}
set_option maxHeartbeats 800000 in
theorem coneExclusion (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (hb : 0 < β) :
    ∃ r > (0:ℝ), ∀ p ∈ cell, X (jacobian u p) ≤ c-β → ∀ q ∈ K, p ≠ q →
      ∀ d : Plane, ‖d‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ r →
      slack u c p q < β/2*dist p q →
      slack u c p q + c*dist (rayDir p q) d*t < β/2*t → p-t • d ∉ K := by
  obtain ⟨r,hr,loc⟩ := uniformChord hs hb
  refine ⟨r,hr,?_⟩
  intro p a x q b n d hd t ht tr l z m
  have cp : 0 < c := by linarith
  have lt : t ≤ dist q p := by
    by_contra! h
    have f := loc p a c x q (h.le.trans tr)
    rw [dist_comm (u q),dist_comm q p] at f
    unfold slack at l
    linarith
  have j : dist (p-t • d) p = t := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hd,mul_one,
      Real.norm_eq_abs,abs_of_pos ht]
  have f := loc p a c x _ (j.le.trans tr)
  rw [j,dist_comm (u (p-_))] at f
  have w := hk.2.2.dist_le_mul _ m _ b
  rw [Real.coe_toNNReal _ cp.le] at w
  have y := toward (e := -d) (v := -rayDir p q) (by rw [norm_neg,rayUnit n])
    (by rw [dist_comm q p,smul_neg,rayScale];abel) ht.le lt
  rw [smul_neg,← sub_eq_add_neg,dist_neg_neg,dist_comm q p] at y
  unfold slack at z
  linarith [dist_triangle (u p) (u (p-t • d)) (u q),mul_le_mul_of_nonneg_left y cp.le]

theorem arcCone (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (hb : 0 < β) :
    ∃ r > (0:ℝ), ∀ (e : Facing) (p q : Plane), (p,q) ∈ arcPairs u K c β e →
      ∀ d : Plane, ‖d‖ = 1 → dist (e.1 : Plane) d ≤ β/(8*c) →
      ∀ t : ℝ, 0 < t → t ≤ r → p-t • d ∉ K := by
  obtain ⟨r,hr,g⟩ := coneExclusion hs hc hk hb
  refine ⟨r,hr,?_⟩
  rintro e p q ⟨⟨a,_,b,x,n,s⟩,arc⟩ d hd ne t ht tr
  change slack u c p q = 0 at s
  have i : dist (rayDir p q) (e.1 : Plane) ≤ β/(4*c) :=
    (mem_closedBall.mp arc).trans (min_le_right _ _)
  have l := (le_div_iff₀ (by linarith : 0 < 4*c)).mp i
  have k := (le_div_iff₀ (by linarith : 0 < 8*c)).mp ne
  apply g p a x q b n d hd t ht tr
  · rw [s];exact mul_pos (half_pos hb) (dist_pos.mpr n)
  rw [s,zero_add]
  apply mul_lt_mul_of_pos_right _ ht
  linarith [mul_le_mul_of_nonneg_left (dist_triangle (rayDir p q) (e.1 : Plane) d)
    (show 0 ≤ c by linarith)]

theorem releaseGap (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (ha : X A ≤ 1) (hp : AffPer A u) (hb : 0 < β) :
    ∃ r > (0:ℝ), ∃ D > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε < min (β/2) ((c-1)/2) →
      ∀ (e : Facing) (p q : Plane), p ∈ cell → X (jacobian u p) ≤ c-β → q ∈ K → p ≠ q →
      dist (rayDir p q) (e.1 : Plane) ≤ β/(4*c) → slack u c p q < ε*dist p q →
      ∀ t : ℝ, 4*D/β*ε ≤ t → t ≤ r → p-t • (e.1 : Plane) ∉ K := by
  obtain ⟨r,hr,g⟩ := coneExclusion hs hc hk hb
  obtain ⟨D,hD,far⟩ := farMargin hs.continuous ha hp hc
  refine ⟨r,hr,D,hD,?_⟩
  intro ε he small e p q a x b n net l t step tr
  obtain ⟨i,j⟩ := lt_min_iff.mp small
  have pd := dist_pos.mpr n
  have bound : dist p q ≤ D := by
    by_contra! k
    unfold slack at l
    linarith [far _ _ k.le,mul_lt_mul_of_pos_right j pd]
  have ht : 0 < t := lt_of_lt_of_le (by positivity) step
  apply g p a x q b n _ (mem_sphere_zero_iff_norm.mp e.1.property) t ht tr
    (l.trans (mul_lt_mul_of_pos_right i pd))
  have f := (le_div_iff₀ (by linarith : 0 < 4*c)).mp net
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at step
  linarith [mul_le_mul_of_nonneg_left f ht.le,mul_le_mul_of_nonneg_left bound he.le]

theorem thinLayer {p e : Plane} {r s w : ℝ} (mp : p ∈ K) (mx : p+s • e ∈ K)
    (hs : |s| ≤ r) (hw : 0 < w)
    (base : ∀ t : ℝ, 0 < t → t ≤ r → p-t • e ∉ K)
    (gap : ∀ t : ℝ, w ≤ t → t ≤ r → p+s • e-t • e ∉ K) : 0 ≤ s ∧ s < w := by
  constructor
  · by_contra! h
    exact base (-s) (neg_pos.mpr h) (by linarith [(abs_le.mp hs).1])
      (by rw [neg_smul,sub_neg_eq_add];exact mx)
  · by_contra! h
    exact gap s h (abs_le.mp hs).2 (by simpa using mp)
#print axioms coneExclusion
#print axioms arcCone
#print axioms releaseGap
#print axioms thinLayer
