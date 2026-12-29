import LStrip
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
theorem nearDLocal {u : Plane → Plane} {c m M ξ : ℝ} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < c) (hm : 0 < m) (hM : 0 < M)
    (hx : 0 ≤ ξ) {σ τ : ℝ → Plane} {L : ℝ → ℝ} {w₀ : ℝ}
    (cs : ContDiffAt ℝ 1 σ w₀) (ct : ContDiffAt ℝ 1 τ w₀) (ha : 0 < rayAlpha σ τ w₀)
    (ml : Measurable L) (mp : Measurable (rayPsi u σ τ))
    {l : NNReal} (hu : LipschitzWith l u) :
    ∃ δ > (0:ℝ), ∀ W ⊆ ball w₀ δ, MeasurableSet W →
    (∀ w ∈ W, σ w ∈ S ∧ ‖τ w‖ = 1 ∧ DifferentiableAt ℝ σ w ∧
      DifferentiableAt ℝ τ w ∧ m ≤ rayPsi u σ τ w ∧ m ≤ rayAlpha σ τ w ∧
      |areaSign 0 (deriv τ w) (τ w)| ≤ M ∧ L w ∈ Icc 0 M) →
    IntegrableOn (fun w => L w*(Y (jacobian u (σ w))+c)*rayAlpha σ τ w) W →
    IntegrableOn (fun w => (Y (jacobian u (σ w))+c)*rayAlpha σ τ w) W →
    ∀ t > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ H : Set Plane,
      (∀ p ∈ H ∩ cell, ∃ w ∈ W, ∃ r > (0:ℝ), p = σ w+r • τ w ∧
        ∃ h a : ℝ, a ≤ L w + η ∧ rayPsi u σ τ w*r^2/2 ≤ (1+η)*h ∧
          h ≤ (1/2+ξ)*ε*a) →
      debit u c ε H ≤ (1/2+ξ)*(∫ w in W, L w*(Y (jacobian u (σ w))+c)*rayAlpha σ τ w)+t := by
  obtain ⟨δ,hd,inj⟩ := localRayStrip cs ct ha
  refine ⟨δ,hd,?_⟩
  intro W sub ms chart i₁ i₂ t ht
  have g := nearDChart hs k lev gap hm hM hx ht ms hd (inj W sub) chart i₁ i₂ hu
  filter_upwards [g,self_mem_nhdsWithin] with η v hn
  filter_upwards [v,self_mem_nhdsWithin] with ε q he
  intro H h
  apply q (capMeas ms ml mp η ξ ε) H
  intro p a
  obtain ⟨w,mw,r,hr,e,b,y,l,j,i⟩ := h p a
  have b₀ := hm.trans_le (chart w mw).2.2.2.2.1
  have n : 0 < η := hn
  have z : 0 < ε := he
  exact ⟨pair w r,⟨mw,hr,(capCover b₀ hr.le z.le hx n.le l j i).2⟩,e.symm⟩
#print axioms nearDLocal
