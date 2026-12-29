import EReg
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem cellLevelNull {J : Plane → Mat} (hp : ∀ p n, J (p+shift n) = J p)
    {c : ℝ} (h : μ {p | X (J p) = c} = 0) :
    volume {p | X (J p) = c} = 0 := by
  let S := {p | X (J p) = c} ∩ cell
  have z : volume S = 0 := by
    unfold μ at h
    rwa [Measure.restrict_apply' cellMeas] at h
  let U := fun n : Z => (fun p => p + shift n) ⁻¹' S
  have a (n : Z) : volume (U n) = 0 := (measure_preimage_add_right _ _ _).trans z
  apply measure_mono_null _ (measure_iUnion_null a)
  intro x hx
  obtain ⟨n,m⟩ := repCell x
  exact mem_iUnion.mpr ⟨n,⟨show X (J (x+shift n)) = c by rw [hp];exact hx,m⟩⟩

theorem countableLevels {J : Plane → Mat} (hj : Continuous J)
    (hp : ∀ p n, J (p+shift n) = J p) :
    {c : ℝ | volume {p | X (J p) = c} ≠ 0}.Countable := by
  refine (Measure.countable_meas_level_set_pos (μ := μ) (Xc.comp hj).measurable).mono ?_
  intro c h
  exact pos_iff_ne_zero.mpr fun e => h (cellLevelNull hp e)

theorem levelsAE {u : Plane → Plane} {A : Mat} (hs : ContDiff ℝ 1 u) (hp : AffPer A u) :
    ∀ᵐ c : ℝ ∂volume, volume {p | X (jacobian u p) = c} = 0 := by
  have h : Continuous (jacobian u) := by
    have e : jacobian u = jet 0 ∘ fderiv ℝ u := by
      funext x
      simp only [Function.comp_apply,jet,zero_add,jacobian]
    rw [e]
    exact (jetC 0).comp (hs.continuous_fderiv one_ne_zero)
  exact ae_iff.mpr ((countableLevels h (jacPeriodic hs hp)).measure_zero volume)
#print axioms cellLevelNull
#print axioms countableLevels
#print axioms levelsAE
