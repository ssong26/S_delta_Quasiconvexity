import LLocal
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey

def lossG (u : Plane → Plane) (c : ℝ) (x : Plane) : ℝ := max 0 (-Gc c (jacobian u x))

/-- plane version of `nearDLocal`: a measurable set of the plane containing all shallow points -/
theorem nearDPlane {u : Plane → Plane} {c m M ξ : ℝ} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < c) (hm : 0 < m) (hM : 0 < M)
    (hx : 0 ≤ ξ) {σ τ : ℝ → Plane} {w₀ : ℝ}
    (cs : ContDiffAt ℝ 1 σ w₀) (ct : ContDiffAt ℝ 1 τ w₀) (ha : 0 < rayAlpha σ τ w₀)
    (mp : Measurable (rayPsi u σ τ)) :
    ∃ δ > (0:ℝ), ∀ (L : ℝ → ℝ), Measurable L → ∀ W ⊆ ball w₀ δ, MeasurableSet W →
    (∀ w ∈ W, σ w ∈ S ∧ ‖τ w‖ = 1 ∧ DifferentiableAt ℝ σ w ∧
      DifferentiableAt ℝ τ w ∧ m ≤ rayPsi u σ τ w ∧ m ≤ rayAlpha σ τ w ∧
      |areaSign 0 (deriv τ w) (τ w)| ≤ M ∧ L w ∈ Icc 0 M) →
    IntegrableOn (fun w => L w*(Y (jacobian u (σ w))+c)*rayAlpha σ τ w) W →
    IntegrableOn (fun w => (Y (jacobian u (σ w))+c)*rayAlpha σ τ w) W →
    ∀ t > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ I : Set Plane, IntegrableOn (lossG u c) I ∧ NullMeasurableSet I ∧
        (∀ w ∈ W, ∀ r > (0:ℝ), ∀ h a : ℝ, a ≤ L w + η → rayPsi u σ τ w*r^2/2 ≤ (1+η)*h →
          h ≤ (1/2+ξ)*ε*a → σ w+r • τ w ∈ I) ∧
      (∫ x in I, lossG u c x)/ε ≤ (1/2+ξ)*(∫ w in W, L w*(Y (jacobian u (σ w))+c)*rayAlpha σ τ w)+t := by
  obtain ⟨d,hd,inj⟩ := localRayStrip cs ct ha
  refine ⟨d,hd,?_⟩
  intro L ml W sub ms chart i₁ i₂ t ht
  have inj := inj W sub
  have j := rayEnvelope hs k lev gap hm hM hx ht
    (ρ := volume.restrict W) (ae_restrict_of_forall_mem ms chart) i₁ i₂
  filter_upwards [j,self_mem_nhdsWithin] with η a hη
  have hn : 0 < η := hη
  filter_upwards [a,capSmall hx hn hm hM.le hd,self_mem_nhdsWithin] with ε b e he
  have hε : 0 < ε := he
  let R := fun w => depthCap η ξ ε (L w) (rayPsi u σ τ w)
  have mt : MeasurableSet (capStrip W R) := capMeas ms ml mp η ξ ε
  have sub : capStrip W R ⊆ capStrip W (fun _ => d) := by
    intro x h
    obtain ⟨_,_,_,_,p,_,_,z⟩ := chart _ h.1
    exact ⟨h.1,h.2.1,h.2.2.trans (e _ _ z.1 z.2 p)⟩
  have cg : Continuous (lossG u c) := by
    have cj := jacSmooth (u := u) (hs.of_le (by simp))
    exact continuous_const.max (gcC.comp (f := fun x => (c,jacobian u x)) (by fun_prop)).neg
  have big := (k.prod (isCompact_closedBall (0:Plane) d)).image
    (show Continuous (fun z : Plane × Plane => z.1+z.2) by fun_prop)
  have ig : IntegrableOn (lossG u c) (rayMap σ τ '' capStrip W R) := by
    apply (cg.continuousOn.integrableOn_compact big).mono_set
    rintro _ ⟨x,h,rfl⟩
    obtain ⟨s,j',_⟩ := chart _ h.1
    refine ⟨(σ (x 0), x 1 • τ (x 0)),⟨s,?_⟩,rfl⟩
    change x 1 • τ (x 0) ∈ closedBall (0:Plane) d
    rw [mem_closedBall,dist_zero_right,norm_smul,j',mul_one,Real.norm_eq_abs,abs_of_pos h.2.1]
    exact (sub h).2.2
  have dW : ∀ w ∈ W, DifferentiableAt ℝ σ w ∧ DifferentiableAt ℝ τ w :=
    fun w h => ⟨(chart w h).2.2.1,(chart w h).2.2.2.1⟩
  obtain ⟨ii,eq⟩ := capImage ms mt (fun _ _ => Real.sqrt_nonneg _) dW (inj.mono sub) ig
  refine ⟨rayMap σ τ '' capStrip W R,ig,?_,?_,?_⟩
  · refine (measurable_image_of_fderivWithin mt (f' := fun x => fderiv ℝ (rayMap σ τ) x) (fun x hx => ?_) (inj.mono sub)).nullMeasurableSet
    have q := (rayJac (dW _ hx.1).1.hasDerivAt (dW _ hx.1).2.hasDerivAt (x 1)).1
    rw [show pair (x 0) (x 1) = x by ext i;fin_cases i <;> rfl] at q
    exact q.hasFDerivAt.hasFDerivWithinAt
  · intro w mw r hr h a l j' i
    have b₀ := hm.trans_le (chart w mw).2.2.2.2.1
    exact ⟨pair w r,⟨mw,hr,(capCover b₀ hr.le hε.le hx hn.le l j' i).2⟩,rfl⟩
  · have := b ii
    rw [eq] at this
    exact this
#print axioms nearDPlane
