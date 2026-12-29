import GammaAxis
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Morrey

theorem gammaGraph {f : Plane → ℝ} {p : Plane} (s : ContDiffAt ℝ 2 f p)
    (n : 0 < ‖fderiv ℝ f p‖) :
    ∃ (i : Fin 2) (σ : ℝ → Plane) (U : Set Plane) (I : Set ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen I ∧
      (∀ t ∈ I, ContDiffAt ℝ 2 σ t ∧ σ t i = t ∧ f (σ t) = f p) ∧
      ∀ x ∈ U, f x = f p → x i ∈ I ∧ σ (x i) = x := by
  obtain ⟨i,h,g⟩ := chooseAxis s n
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
  refine ⟨i,σ,H.source ∩ ((fun x : Plane => x i) ⁻¹' I),I,H.open_source.inter (op.preimage co),
    ⟨h.mem_toOpenPartialHomeomorph_source e a,m⟩,op,?_,?_⟩
  · intro t mt
    have eq : levelMap f i (σ t) = l t := H.right_inv (sub mt).2
    have j := congrArg (fun x : Plane => x 0) eq
    have k := congrArg (fun x : Plane => x 1) eq
    simp [levelMap,l,e0,e1,pair] at j k
    exact ⟨(sub mt).1,j,k⟩
  · intro x hx q
    refine ⟨hx.2,?_⟩
    change H.symm (x i • e0 + f p • e1) = x
    rw [← q]
    exact H.left_inv hx.1
#print axioms gammaGraph

