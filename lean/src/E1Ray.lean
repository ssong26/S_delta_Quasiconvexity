import E1Hits
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem transverseRoot8 {f : Plane → ℝ} (hf : Continuous f) {p e : Plane}
    (he : ‖e‖ = 1) {c d K : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (b : f p < c)
    (quad : ∀ x, dist x p ≤ d →
      ‖f x-f p-fderiv ℝ f p (x-p)‖ ≤ K*dist x p^2)
    (cross : c-f p ≤ (|fderiv ℝ f p e|-K*d)*d) :
    ∃ (s : Plane) (o : Bool), f s = c ∧ dist p s ≤ d ∧
      p = s + (if o then dist p s else -dist p s) • e ∧
      |c-f p-|fderiv ℝ f p e| *dist p s| ≤ K*d*dist p s := by
  obtain ⟨o,t,ht,H,r⟩ : ∃ (o : Bool) (t : Plane), ‖t‖ = 1 ∧
      fderiv ℝ f p t = |fderiv ℝ f p e| ∧ t = (if o then -e else e) := by
    rcases le_total 0 (fderiv ℝ f p e) with h|h
    · exact ⟨false,e,he,(abs_of_nonneg h).symm,rfl⟩
    · exact ⟨true,-e,by simp [he],by rw [map_neg,abs_of_nonpos h],rfl⟩
  have len (x : ℝ) (hx : 0 ≤ x) : dist (p+x • t) p = x := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,ht,mul_one,Real.norm_eq_abs,abs_of_nonneg hx]
  have est (x : ℝ) (h : x ∈ Icc 0 d) :
      |f (p+x • t)-f p-|fderiv ℝ f p e| *x| ≤ K*d*x := by
    have q := quad _ ((len x h.1).le.trans h.2)
    rw [len x h.1,add_sub_cancel_left,map_smul,smul_eq_mul,H,Real.norm_eq_abs,mul_comm x] at q
    exact q.trans (by rw [sq,← mul_assoc];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 hK) h.1)
  have endpt : c ≤ f (p+d • t) := by
    linarith [(abs_le.mp (est d ⟨hd.le,le_rfl⟩)).1]
  have co : Continuous (fun x : ℝ => f (p+x • t)) := by fun_prop
  obtain ⟨x,h,y⟩ := intermediate_value_Icc hd.le co.continuousOn
    (show c ∈ Icc (f (p+(0:ℝ) • t)) (f (p+d • t)) from ⟨by simpa using b.le,endpt⟩)
  change f (p+x • t) = c at y
  refine ⟨p+x • t,o,y,?_,?_,?_⟩
  · rw [dist_comm,len x h.1];exact h.2
  · rw [dist_comm,len x h.1,r]
    cases o <;> simp
  · rw [dist_comm,len x h.1,← y];exact est x h
#print axioms transverseRoot8
