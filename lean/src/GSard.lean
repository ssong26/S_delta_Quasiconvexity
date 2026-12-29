import Mathlib
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey

theorem isolatedCountable {W : Type*} [TopologicalSpace W] [SecondCountableTopology W] {T : Set W}
    (h : ∀ x ∈ T, ∀ᶠ y in 𝓝[≠] x, y ∉ T) : T.Countable := by
  have : DiscreteTopology T := by
    rw [discreteTopology_subtype_iff]
    intro x m
    refine disjoint_iff.mp (Filter.disjoint_principal_right.mpr ?_)
    exact h x m
  exact countable_coe_iff.mp (countable_of_Lindelof_of_discrete)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- complete a surjection of `V × W` onto `F` to an equivalence -/
theorem complete (f : V × W →L[ℝ] F) (sur : Function.Surjective f) (dim : Module.finrank ℝ F = Module.finrank ℝ V) :
    ∃ e : (V × W) ≃L[ℝ] F × W, ∀ z, (e z).1 = f z := by
  obtain ⟨g,hg⟩ := f.ker.exists_isCompl
  have fr : Module.finrank ℝ f.ker = Module.finrank ℝ W := by
    have := f.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,dim] at this
    change Module.finrank ℝ (LinearMap.ker f.toLinearMap) = _
    omega
  let k : f.ker ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ fr
  let pr := f.ker.projectionOnto g hg
  let l : V × W →ₗ[ℝ] F × W := f.toLinearMap.prod (k.toLinearMap ∘ₗ pr)
  have inj : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have a : f z = 0 := congrArg Prod.fst hz
    have b : k (pr z) = 0 := congrArg Prod.snd hz
    have b' : pr z = 0 := k.map_eq_zero_iff.mp b
    have : pr z = ⟨z,a⟩ := Submodule.projectionOnto_apply_left hg ⟨z,a⟩
    rw [this] at b'
    exact congrArg Subtype.val b'
  let e := LinearEquiv.ofInjectiveOfFinrankEq l inj (by rw [Module.finrank_prod,Module.finrank_prod,dim])
  exact ⟨e.toContinuousLinearEquiv,fun z => rfl⟩

theorem genericZeros [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ F = Module.finrank ℝ V)
    {O : Set (V × W)} (G : V × W → F) (sm : ∀ z ∈ O, G z = 0 → ContDiffAt ℝ 1 G z)
    (sur : ∀ z ∈ O, G z = 0 → ∀ v : F, ∃ w : V × W, fderiv ℝ G z w = v) :
    ∀ᵐ w ∂μ, {p : V | (p,w) ∈ O ∧ G (p,w) = 0}.Countable := by
  let Zs := {z | z ∈ O ∧ G z = 0}
  have loc (z) (m : z ∈ Zs) : ∃ N ∈ 𝓝 z, ∀ᵐ w ∂μ, {p : V | (p,w) ∈ Zs ∩ N}.Countable := by
    have c := sm z m.1 m.2
    obtain ⟨e,he⟩ := complete (fderiv ℝ G z) (sur z m.1 m.2) dim
    let L : V × W →L[ℝ] W := (ContinuousLinearMap.snd ℝ F W).comp (e : V × W →L[ℝ] F × W)
    let Θ : V × W → F × W := fun z => (G z,L z)
    have cΘ : ContDiffAt ℝ 1 Θ z := c.prodMk L.contDiff.contDiffAt
    have dΘ : HasFDerivAt Θ (e : V × W →L[ℝ] F × W) z := by
      have := (c.differentiableAt one_ne_zero).hasFDerivAt.prodMk L.hasFDerivAt
      convert this using 1
      ext w <;> simp [L,he]
    let φ := cΘ.toOpenPartialHomeomorph Θ dΘ one_ne_zero
    have cg : ContDiffAt ℝ 1 φ.symm (Θ z) := cΘ.to_localInverse dΘ one_ne_zero
    have zs : z ∈ φ.source := cΘ.mem_toOpenPartialHomeomorph_source dΘ one_ne_zero
    have coe : (φ : V × W → F × W) = Θ := cΘ.toOpenPartialHomeomorph_coe dΘ one_ne_zero
    let A := {y | ContDiffAt ℝ 1 φ.symm y}
    have mA : A ∈ 𝓝 (Θ z) := cg.eventually (by simp)
    let N := φ.source ∩ Θ ⁻¹' A
    refine ⟨N,Filter.inter_mem (φ.open_source.mem_nhds zs) (cΘ.continuousAt.preimage_mem_nhds mA),?_⟩
    let Q : W → V × W := fun ζ => φ.symm (0,ζ)
    let H : W → W := fun ζ => (Q ζ).2
    let B := {ζ : W | ((0:F),ζ) ∈ A}
    have dH (ζ) (h : ζ ∈ B) : HasFDerivAt H (fderiv ℝ H ζ) ζ := by
      have a : DifferentiableAt ℝ φ.symm ((0:F),ζ) := (show ContDiffAt ℝ 1 φ.symm ((0:F),ζ) from h).differentiableAt one_ne_zero
      have b : DifferentiableAt ℝ (fun ζ : W => ((0:F),ζ)) ζ := by fun_prop
      exact ((a.comp ζ b).snd).hasFDerivAt
    let Cr := {ζ ∈ B | (fderiv ℝ H ζ).det = 0}
    have nul : μ (H '' Cr) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun ζ h => (dH ζ h.1).hasFDerivWithinAt) (fun ζ h => h.2)
    have : ∀ᵐ w ∂μ, w ∉ H '' Cr := measure_eq_zero_iff_ae_notMem.mp nul
    filter_upwards [this] with w hw
    let T := {ζ ∈ B | H ζ = w}
    have cT : T.Countable := by
      apply isolatedCountable
      rintro ζ ⟨hB,hH⟩
      have nd : (fderiv ℝ H ζ).det ≠ 0 := fun d => hw ⟨ζ,⟨hB,d⟩,hH⟩
      let E := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (fderiv ℝ H ζ) nd
      have ev := (dH ζ hB).eventually_ne (c := w) ⟨_,E.antilipschitz⟩
      filter_upwards [ev] with y hy h
      exact hy h.2
    refine (cT.image (fun ζ => (Q ζ).1)).mono ?_
    rintro p ⟨s,n⟩
    have k : φ.symm (Θ (p,w)) = (p,w) := by rw [← coe];exact φ.left_inv n.1
    have k0 : Θ (p,w) = (0,L (p,w)) := by unfold Θ;rw [s.2]
    rw [k0] at k
    refine ⟨L (p,w),⟨?_,?_⟩,?_⟩
    · have := n.2;rw [mem_preimage,k0] at this;exact this
    · change (φ.symm (0,L (p,w))).2 = w;rw [k]
    · change (φ.symm (0,L (p,w))).1 = p;rw [k]
  choose! N hN ae using loc
  obtain ⟨T,sT,cT,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := Zs)
    (fun z m => mem_nhdsWithin_of_mem_nhds (hN z m))
  have : ∀ᵐ w ∂μ, ∀ z ∈ T, {p : V | (p,w) ∈ Zs ∩ N z}.Countable :=
    (ae_ball_iff cT).mpr fun z m => ae z (sT m)
  filter_upwards [this] with w h
  refine (cT.biUnion h).mono fun p m => ?_
  obtain ⟨z,hz,hn⟩ := mem_iUnion₂.mp (cov (show (p,w) ∈ Zs from m))
  exact mem_iUnion₂.mpr ⟨z,hz,m,hn⟩
#print axioms genericZeros
