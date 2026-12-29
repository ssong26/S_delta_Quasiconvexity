import E1Coordinates
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey
def psi8 (u : Plane → Plane) (p : Plane) : ℝ :=
  let f := fun x => X (jacobian u x)
  |fderiv ℝ f p (topRay8 u p)|

theorem psiLip8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {T : Set Plane} (k : IsCompact T)
    (gap : ∀ p ∈ T, |Y (jacobian u p)| < X (jacobian u p)) :
    ∃ L : NNReal, LipschitzOnWith L (psi8 u) T := by
  let f := fun x => X (jacobian u x)
  have loc : LocallyLipschitzOn T (psi8 u) := by
    intro p i
    obtain ⟨τ,j⟩ := smoothTau hs (gap p i)
    have sm : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
      (levelSmoothTwo hs (gap p i)).fderiv_right (by norm_num)
    let b := fun x => fderiv ℝ f x (τ x)
    have h : ContDiffAt ℝ 1 b p := (sm.clm_apply (j.self_of_nhds.1.of_le (by norm_num)))
    obtain ⟨L,U,l,w⟩ := h.exists_lipschitzOnWith
    let V := {x | ‖τ x‖ = 1 ∧ ‖fderiv ℝ u x (τ x)‖ = X (jacobian u x)}
    have v : V ∈ 𝓝 p := j.mono (fun _ h => h.2)
    have eq (x) (y : x ∈ T ∩ (U ∩ V)) : psi8 u x = |b x| := by
      obtain ⟨t,_,h₁,h₂⟩ := y
      have ex : ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u x t‖ = X (jacobian u x) := ⟨_,h₁,h₂⟩
      have cp : 0 < X (jacobian u x) := by linarith [gap x t,abs_nonneg (Y (jacobian u x))]
      have z := topUnique cp rfl (gap x t) h₁ ex.choose_spec.1 h₂ ex.choose_spec.2
      unfold psi8 topRay8 b
      rw [dite_eq_left ex]
      rcases z with z|z <;> simp [z,f]
    refine ⟨L,T ∩ (U ∩ V),inter_mem_nhdsWithin _ (inter_mem l v),?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x y z t
    rw [eq x y,eq z t,Real.dist_eq]
    exact (abs_abs_sub_abs_le _ _).trans (w.dist_le_mul x y.2.1 z t.2.1)
  exact loc.exists_lipschitzOnWith_of_compact k
#print axioms psiLip8


theorem psiScale8 {u : Plane → Plane} (p : Plane)
    (h : 0 < ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) :
    psi8 u p = ‖fderiv ℝ (fun x => X (jacobian u x)) p‖*alpha8 u p := by
  unfold psi8 alpha8
  simp only [grad,LinearIsometryEquiv.norm_map,abs_div,abs_of_pos h]
  rw [mul_div_cancel₀ _ h.ne']
#print axioms psiScale8


theorem psiAxis8 {u : Plane → Plane} {p v e : Plane}
    (gap : |Y (jacobian u p)| < X (jacobian u p))
    (hv : ‖v‖ = 1) (top : ‖fderiv ℝ u p v‖ = X (jacobian u p)) :
    let f := fun x => X (jacobian u x)
    |(|fderiv ℝ f p e|) - psi8 u p| ≤ ‖fderiv ℝ f p‖*dist e v := by
  intro f
  have ex : ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u p t‖ = X (jacobian u p) := ⟨_,hv,top⟩
  have cp : 0 < X (jacobian u p) := by linarith [abs_nonneg (Y (jacobian u p))]
  have z := topUnique cp rfl gap hv ex.choose_spec.1 top ex.choose_spec.2
  have eq : psi8 u p = |fderiv ℝ f p v| := by
    unfold psi8 topRay8
    rw [dite_eq_left ex]
    rcases z with z|z <;> simp [z,f]
  rw [eq]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← map_sub,← Real.norm_eq_abs,dist_eq_norm]
  exact (fderiv ℝ f p).le_opNorm _
#print axioms psiAxis8
