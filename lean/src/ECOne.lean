import EReg
import EBoundary
open Set
noncomputable section
namespace Morrey
theorem affinePeriodicLip {u : Plane → Plane} {A : Mat} (hs : ContDiff ℝ 1 u) (hp : AffPer A u) :
    ∃ k : NNReal, LipschitzWith k u := by
  have e : jacobian u = jet 0 ∘ fderiv ℝ u := by
    funext x
    simp only [Function.comp_apply,jet,zero_add,jacobian]
  have j : Continuous (jacobian u) := by
    rw [e]
    exact (jetC 0).comp (hs.continuous_fderiv one_ne_zero)
  obtain ⟨C,h⟩ := compactCell.exists_bound_of_continuousOn (Xc.comp j).continuousOn
  have b (x : Plane) (_ : x ∈ (univ : Set Plane)) : ‖fderiv ℝ u x‖ ≤ (C.toNNReal : ℝ) := by
    obtain ⟨n,hn⟩ := repCell x
    apply (jacOp x).trans
    rw [← jacPeriodic hs hp x n]
    exact (le_abs_self _).trans ((h _ hn).trans (Real.le_coe_toNNReal _))
  refine ⟨C.toNNReal,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs.differentiable one_ne_zero z) b (mem_univ y) (mem_univ x)

theorem lemma5 {u : Plane → Plane} {A : Mat} (hs : ContDiff ℝ 1 u)
    (ha : X A ≤ 1) (hp : AffPer A u) {c : ℝ} (hc : 1 < c) :
    (∃ K, allowed u c K ∧ score u c K = bestH u c) ∧
    rightUpper (rate u) c ∧ leftLower (rate u) c := by
  obtain ⟨k,l⟩ := affinePeriodicLip hs hp
  exact ⟨attainH l ha hp hc,upperH l ha hp hc,lowerH l ha hp hc⟩
#print axioms affinePeriodicLip
#print axioms lemma5
