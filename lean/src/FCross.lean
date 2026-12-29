import FStrip
open Set MeasureTheory Metric
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {p q s t z : Plane}

theorem scalarLine (n : p ≠ q) (a : areaSign p q s = 0) :
    ∃ r : ℝ, s = p + r • (q-p) := by
  unfold areaSign at a
  by_cases h : q 0 - p 0 = 0
  · have k : q 1 - p 1 ≠ 0 := by
      intro l
      apply n
      ext i
      fin_cases i <;> simp <;> linarith
    rw [h,zero_mul,zero_sub,neg_eq_zero] at a
    have d := (mul_eq_zero.mp a).resolve_left k
    refine ⟨(s 1-p 1)/(q 1-p 1),?_⟩
    ext i
    fin_cases i <;> simp [h] <;> (try field_simp) <;> linarith
  · refine ⟨(s 0-p 0)/(q 0-p 0),?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> linarith

theorem outerScalar (o : outerPair u K c p q) (m : s ∈ K) (g : slack u c p s = 0)
    {r : ℝ} (a : s = p + r • (q-p)) : r ≤ 1 := by
  by_contra! h
  have l : 0 < r := by linarith
  have eq : p-s = r • (p-q) := by rw [a,smul_sub,smul_sub];abel
  have d : dist p s = r * dist p q := by
    rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_of_pos l,dist_eq_norm]
  have e : rayDir p s = rayDir p q := by
    unfold rayDir
    rw [d,eq,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ l.ne',mul_one]
  have t := o.2.2.2.2 s m g e
  nlinarith [dist_pos.mpr o.2.2.1]

theorem segmentScalar (o : outerPair u K c p q) (b : outerPair u K c q p)
    (m : s ∈ K) (g : slack u c p s = 0) (k : slack u c q s = 0)
    (h : areaSign p q s = 0) :
    ∃ r ∈ Icc (0:ℝ) 1, s = p + r • (q-p) := by
  obtain ⟨r,a⟩ := scalarLine o.2.2.1 h
  have j := outerScalar b m k (show s = q+(1-r) • (p-q) by
    rw [a,sub_smul,one_smul,smul_sub,smul_sub];abel)
  exact ⟨r,⟨by linarith,outerScalar o m g a⟩,a⟩

theorem fullChord (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c) (eq : EqOn v u K)
    (o : outerPair u K c p q) (b : outerPair u K c q p)
    (clean : ∀ r ∈ K, slack u c p r = 0 → slack u c q r = 0 → areaSign p q r = 0)
    (ms : s ∈ K) (mt : t ∈ K) (st : slack u c s t = 0) (h : z ∈ openSegment ℝ p q) (l : z ∈ segment ℝ s t)
    (len : dist p q ≤ dist s t) :
    (p = s ∧ q = t) ∨ (p = t ∧ q = s) := by
  have d {x y} (a : outerPair u K c x y) : deficit v c x y = 0 := by
    rw [deficit,eq a.1,eq a.2.1,← sub_eq_zero.mp a.2.2.2.1,mul_pow,sub_self]
  have d₁ : deficit v c s t = 0 := by
    rw [deficit,eq ms,eq mt,← sub_eq_zero.mp st,mul_pow,sub_self]
  have a := (lemma9 hv hc (d o) d₁ h l).1
  let C := convexHull ℝ (segment ℝ p q ∪ segment ℝ s t)
  have inc : segment ℝ p q ∪ segment ℝ s t ⊆ C := subset_convexHull _ _
  have j (x) (m : x ∈ K) (mx : x ∈ segment ℝ s t) :
      ∃ r ∈ Icc (0:ℝ) 1, x = p + r • (q-p) := by
    have e (y) (my : y ∈ K) (ny : y ∈ segment ℝ p q) : slack u c y x = 0 := by
      rw [slack,← eq my,← eq m,a y (inc (Or.inl ny)) x (inc (Or.inr mx)),sub_self]
    have i := e p o.1 (left_mem_segment ..)
    have k := e q b.1 (right_mem_segment ..)
    exact segmentScalar o b m i k (clean x m i k)
  obtain ⟨r,⟨r0,r1⟩,rs⟩ := j s ms (left_mem_segment ..)
  obtain ⟨w,⟨w0,w1⟩,wt⟩ := j t mt (right_mem_segment ..)
  rw [rs,wt,dist_add_left,dist_eq_norm (r • _),← sub_smul,norm_smul,Real.norm_eq_abs,
    ← dist_eq_norm,dist_comm q p] at len
  have i : 1 ≤ |r-w| := le_of_mul_le_mul_right (by simpa using len) (dist_pos.mpr o.2.2.1)
  rcases le_abs.mp i with i|i
  · right
    rw [show r = 1 by linarith,one_smul,add_sub_cancel] at rs
    rw [show w = 0 by linarith,zero_smul,add_zero] at wt
    exact ⟨wt.symm,rs.symm⟩
  · left
    rw [show w = 1 by linarith,one_smul,add_sub_cancel] at wt
    rw [show r = 0 by linarith,zero_smul,add_zero] at rs
    exact ⟨rs.symm,wt.symm⟩
#print axioms scalarLine
#print axioms outerScalar
#print axioms segmentScalar
#print axioms fullChord

theorem insideChord {l : Plane} {r : ℝ} (n : p ≠ q)
    (h : dist p l + dist l q = dist p q) (a : -dist l p < r) (b : r < dist l q) :
    l + r • rayDir q p ∈ openSegment ℝ p q := by
  have d := dist_pos.mpr n
  obtain ⟨i,j,_,j0,k,t⟩ := (show l ∈ segment ℝ p q from mem_segment_iff_wbtw.mpr
    (dist_add_dist_eq_iff.mp h))
  have f : l = p + j • (q-p) := by
    rw [← t,show i = 1-j by linarith,sub_smul,one_smul,smul_sub];abel
  have m : dist l p = j * dist p q := by
    rw [f,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg j0,
      ← dist_eq_norm,dist_comm]
  rw [dist_comm p l,m] at h
  rw [m,← neg_mul] at a
  let w := j+r/dist p q
  have u : 0 < w := by
    unfold w
    linarith [(lt_div_iff₀ d).mpr a]
  have v : w < 1 := by
    unfold w
    linarith [(div_lt_iff₀ d).mpr (show r < (1-j)*dist p q by linarith)]
  refine ⟨1-w,w,sub_pos.mpr v,u,by ring,?_⟩
  rw [f,rayDir,dist_comm q p,smul_smul]
  unfold w
  rw [div_eq_mul_inv,sub_smul,one_smul,add_smul,add_smul,smul_sub,smul_sub]
  abel
#print axioms insideChord


