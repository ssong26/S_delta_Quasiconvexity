import E2Axis
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Morrey

theorem slopeGraph8 {f : Plane → ℝ} {p : Plane} (s : ContDiffAt ℝ 2 f p)
    (n : 0 < ‖fderiv ℝ f p‖) :
    ∃ (i : Fin 2) (σ : ℝ → Plane) (U : Set Plane) (I : Set ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen I ∧
      (∀ t ∈ I, ContDiffAt ℝ 2 σ t ∧ σ t i = t ∧ f (σ t) = f p ∧ ‖deriv σ t‖ ≤ 2) ∧
      ∀ x ∈ U, f x = f p → x i ∈ I ∧ σ (x i) = x := by
  obtain ⟨i,h,g,bound⟩ := slopeAxis8 s n
  let F := levelMap f i
  let D := (LinearMap.equivOfDetNeZero (fderiv ℝ F p).toLinearMap g).toContinuousLinearEquiv
  have e : HasFDerivAt F (D : Plane →L[ℝ] Plane) p :=
    (h.differentiableAt (by norm_num)).hasFDerivAt
  have a : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let H := h.toOpenPartialHomeomorph F e a
  let l := fun t : ℝ => t • e0 + f p • e1
  let σ := H.symm ∘ l
  have cl : ContDiff ℝ 2 l := by unfold l;fun_prop
  have inv : ContDiffAt ℝ 2 H.symm (l (p i)) := h.to_localInverse e a
  have sm : ContDiffAt ℝ 2 σ (p i) := inv.comp _ cl.contDiffAt
  have v : ∀ᶠ t in 𝓝 (p i), ContDiffAt ℝ 2 σ t ∧ l t ∈ H.target :=
    (sm.eventually (by simp)).and (cl.continuous.continuousAt.eventually
      (H.open_target.eventually_mem (h.image_mem_toOpenPartialHomeomorph_target e a)))
  obtain ⟨I,sub,op,m⟩ := _root_.mem_nhds_iff.mp v
  have co : Continuous (fun x : Plane => x i) := by fun_prop
  have center : σ (p i) = p := H.left_inv (h.mem_toOpenPartialHomeomorph_source e a)
  have base (t) (mt : t ∈ I) : σ t i = t ∧ f (σ t) = f p := by
    have eq : levelMap f i (σ t) = l t := H.right_inv (sub mt).2
    have j := congrArg (fun x : Plane => x 0) eq
    have k := congrArg (fun x : Plane => x 1) eq
    simp [levelMap,l,e0,e1,pair] at j k
    exact ⟨j,k⟩
  have d := (sm.differentiableAt (by norm_num)).hasDerivAt
  have fast : ‖deriv σ (p i)‖ < 2 := by
    apply bound
    · let P : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
      have j : HasDerivAt (P ∘ σ) 1 (p i) := (hasDerivAt_id' _).congr_of_eventuallyEq (by
        filter_upwards [op.mem_nhds m] with x q;exact (base x q).1)
      exact (P.hasFDerivAt.comp_hasDerivAt _ d).unique j
    · have j : HasDerivAt (f ∘ σ) 0 (p i) := (hasDerivAt_const _ _).congr_of_eventuallyEq (by
        filter_upwards [op.mem_nhds m] with x q;exact (base x q).2)
      rw [← center] at s
      have v := ((s.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ d).unique j
      rw [center] at v
      exact v
  have cd : ContinuousAt (deriv σ) (p i) := by
    exact (sm.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  obtain ⟨J,bj,oj,mj⟩ := _root_.mem_nhds_iff.mp (Filter.Eventually.and (show ∀ᶠ x in 𝓝 (p i), x ∈ I from op.mem_nhds m)
    (cd.norm.eventually (gt_mem_nhds fast)))
  refine ⟨i,σ,H.source ∩ ((fun x : Plane => x i) ⁻¹' J),J,H.open_source.inter (oj.preimage co),
    ⟨h.mem_toOpenPartialHomeomorph_source e a,mj⟩,oj,?_,?_⟩
  · intro t mt
    obtain ⟨w,y⟩ := bj mt
    exact ⟨(sub w).1,(base t w).1,(base t w).2,y.le⟩
  · intro x hx q
    refine ⟨hx.2,?_⟩
    change H.symm (x i • e0 + f p • e1) = x
    rw [← q]
    exact H.left_inv hx.1
#print axioms slopeGraph8
