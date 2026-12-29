import FlatTop8
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey
theorem alphaMeas8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) :
    Measurable (alpha8 u) := by
  let T := {p | |Y (jacobian u p)| < X (jacobian u p)}
  have J := jacSmooth (hs.of_le (by simp) : ContDiff ℝ 1 u)
  have op : IsOpen T := isOpen_lt (Yc.comp J).abs (Xc.comp J)
  have gap (p) (i : p ∈ T) : |Y (jacobian u p)| < X (jacobian u p) := i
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
  have m : Measurable (psi8 u) := by
    apply measurable_of_restrict_of_restrict_compl op.measurableSet
    · exact (continuousOn_iff_continuous_restrict.mp loc.continuousOn).measurable
    · let t := pickTop8 (fun t => ‖t‖ = 1)
      have e : Tᶜ.domRestrict (psi8 u) = fun x : ↥(Tᶜ) => |fderiv ℝ f x.val t| := by
        funext x
        change |fderiv ℝ f x.val (topRay8 u x.val)| = _
        rw [flatChoice8 (not_lt.mp x.property)]
      rw [e]
      exact continuous_abs.measurable.comp ((measurable_fderiv_apply_const ℝ f t).comp measurable_subtype_coe)
  have eq : alpha8 u = fun x => psi8 u x / ‖fderiv ℝ f x‖ := by
    ext x
    simp [alpha8,psi8,grad,abs_div,f]
  rw [eq]
  exact m.div (measurable_fderiv ℝ f).norm
#print axioms alphaMeas8
