import D8Stage
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def topRay8 (u : Plane → Plane) (p : Plane) : Plane := by
  classical
  exact if h : ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u p t‖ = X (jacobian u p)
    then h.choose else 0

def alpha8 (u : Plane → Plane) (p : Plane) : ℝ :=
  let f := fun x => X (jacobian u x)
  |fderiv ℝ f p (topRay8 u p) / ‖grad f p‖|

theorem alphaLip8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {a B m g r : ℝ} (ha : 1 < a) (hm : 0 < m) (hg : 0 < g) (hr : 0 < r)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) :
    ∃ L ≥ (0:ℝ), ∀ c ∈ Icc a B, ∀ p ∈ band8 u c, ∀ q ∈ band8 u c,
      alpha8 u p ≤ alpha8 u q + L*dist p q := by
  let f := fun x => X (jacobian u x)
  have hf : Continuous f := Xc.comp (jacSmooth (hs.of_le (by simp)))
  let T := closedBall (0 : Plane) 3 ∩ f ⁻¹' Icc a B
  have k : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hf)
  have gap (p) (i : p ∈ T) : |Y (jacobian u p)| < X (jacobian u p) := by
    have v := N1 _ i.2 p (by change |f p-f p| < r;simpa using hr)
    change g ≤ X (jacobian u p)-|Y (jacobian u p)| at v
    linarith
  have loc : LocallyLipschitzOn T (alpha8 u) := by
    intro p i
    obtain ⟨τ,j⟩ := smoothTau hs (gap p i)
    have sm : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
      (levelSmoothTwo hs (gap p i)).fderiv_right (by norm_num)
    have gr : ContDiffAt ℝ 1 (grad f) p :=
      (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
        |>.contDiffAt.comp p sm
    have n : grad f p ≠ 0 := by
      apply norm_pos_iff.mp
      simpa [grad] using hm.trans_le (N2 _ i.2 p (by change |f p-f p| < r;simpa using hr))
    let b := fun x => fderiv ℝ f x (τ x) / ‖grad f x‖
    have h : ContDiffAt ℝ 1 b p := (sm.clm_apply (j.self_of_nhds.1.of_le (by norm_num))).div
      (gr.norm ℝ n) (norm_ne_zero_iff.mpr n)
    obtain ⟨L,U,l,w⟩ := h.exists_lipschitzOnWith
    let V := {x | ‖τ x‖ = 1 ∧ ‖fderiv ℝ u x (τ x)‖ = X (jacobian u x)}
    have v : V ∈ 𝓝 p := j.mono (fun _ h => h.2)
    have eq (x) (y : x ∈ T ∩ (U ∩ V)) : alpha8 u x = |b x| := by
      obtain ⟨t,_,h₁,h₂⟩ := y
      have ex : ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u x t‖ = X (jacobian u x) := ⟨_,h₁,h₂⟩
      have cp : 0 < X (jacobian u x) := by linarith [gap x t,abs_nonneg (Y (jacobian u x))]
      have z := topUnique cp rfl (gap x t) h₁ ex.choose_spec.1 h₂ ex.choose_spec.2
      unfold alpha8 topRay8 b
      rw [dite_eq_left ex]
      rcases z with z|z <;> simp [z,f,neg_div]
    refine ⟨L,T ∩ (U ∩ V),inter_mem_nhdsWithin _ (inter_mem l v),?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x y z t
    rw [eq x y,eq z t,Real.dist_eq]
    exact (abs_abs_sub_abs_le _ _).trans (w.dist_le_mul x y.2.1 z t.2.1)
  obtain ⟨L,e⟩ := loc.exists_lipschitzOnWith_of_compact k
  refine ⟨L,L.coe_nonneg,?_⟩
  intro c hc p hp q hq
  have t (x) (j : x ∈ band8 u c) : x ∈ T := ⟨j.1,show f x ∈ Icc a B by
    rw [show f x = c from j.2];exact hc⟩
  have v := e.dist_le_mul p (t p hp) q (t q hq)
  rw [Real.dist_eq] at v
  linarith [(abs_le.mp v).2]
#print axioms alphaLip8
