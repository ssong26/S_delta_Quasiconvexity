import LImage
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
set_option maxHeartbeats 700000 in
theorem nearDChart {u : Plane → Plane} {c m M ξ t : ℝ} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < c) (hm : 0 < m) (hM : 0 < M)
    (hx : 0 ≤ ξ) (ht : 0 < t) {σ τ : ℝ → Plane} {L : ℝ → ℝ}
    {W : Set ℝ} (ms : MeasurableSet W) {d : ℝ} (hd : 0 < d)
    (inj : InjOn (rayMap σ τ) (capStrip W (fun _ => d)))
    (chart : ∀ w ∈ W, σ w ∈ S ∧ ‖τ w‖ = 1 ∧ DifferentiableAt ℝ σ w ∧
      DifferentiableAt ℝ τ w ∧ m ≤ rayPsi u σ τ w ∧ m ≤ rayAlpha σ τ w ∧
      |areaSign 0 (deriv τ w) (τ w)| ≤ M ∧ L w ∈ Icc 0 M)
    (i₁ : IntegrableOn (fun w => L w*(Y (jacobian u (σ w))+c)*rayAlpha σ τ w) W)
    (i₂ : IntegrableOn (fun w => (Y (jacobian u (σ w))+c)*rayAlpha σ τ w) W)
    {l : NNReal} (hu : LipschitzWith l u) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let R := fun w => depthCap η ξ ε (L w) (rayPsi u σ τ w)
      MeasurableSet (capStrip W R) → ∀ H : Set Plane, H ∩ cell ⊆ rayMap σ τ '' capStrip W R →
      debit u c ε H ≤ (1/2+ξ)*(∫ w in W, L w*(Y (jacobian u (σ w))+c)*rayAlpha σ τ w)+t := by
  have j := rayEnvelope hs k lev gap hm hM hx ht
    (ρ := volume.restrict W) (ae_restrict_of_forall_mem ms chart) i₁ i₂
  filter_upwards [j,self_mem_nhdsWithin] with η a hη
  have hn : 0 < η := hη
  filter_upwards [a,capSmall hx hn hm hM.le hd,self_mem_nhdsWithin] with ε b e he
  intro R mt H cover
  have sub : capStrip W R ⊆ capStrip W (fun _ => d) := by
    intro x h
    obtain ⟨_,_,_,_,p,_,_,z⟩ := chart _ h.1
    exact ⟨h.1,h.2.1,h.2.2.trans (e _ _ z.1 z.2 p)⟩
  let g := fun x => max 0 (-Gc c (jacobian u x))
  have cg : Continuous g := by
    have cj := jacSmooth (u := u) (hs.of_le (by simp))
    exact continuous_const.max (gcC.comp (f := fun x => (c,jacobian u x)) (by fun_prop)).neg
  have big := (k.prod (isCompact_closedBall (0:Plane) d)).image
    (show Continuous (fun z : Plane × Plane => z.1+z.2) by fun_prop)
  have ig : IntegrableOn g (rayMap σ τ '' capStrip W R) := by
    apply (cg.continuousOn.integrableOn_compact big).mono_set
    rintro _ ⟨x,h,rfl⟩
    obtain ⟨s,j',_⟩ := chart _ h.1
    refine ⟨(σ (x 0), x 1 • τ (x 0)),⟨s,?_⟩,rfl⟩
    change x 1 • τ (x 0) ∈ closedBall (0:Plane) d
    rw [mem_closedBall,dist_zero_right,norm_smul,j',mul_one,Real.norm_eq_abs,abs_of_pos h.2.1]
    exact (sub h).2.2
  obtain ⟨ii,eq⟩ := capImage ms mt (fun _ _ => Real.sqrt_nonneg _)
    (fun w h => ⟨(chart w h).2.2.1,(chart w h).2.2.2.1⟩) (inj.mono sub) ig
  refine (debitEnvelope hu he cover ig).trans ?_
  rw [← eq]
  exact b ii
#print axioms nearDChart
