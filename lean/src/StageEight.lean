import PostE4
import E3Stage
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal
noncomputable section
namespace Morrey
set_option maxHeartbeats 3000000 in
theorem stageEight {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    {A : Mat} (hs : ContDiff ℝ ∞ u) (ha : X A ≤ 1) (hp : AffPer A u)
    {c₀ r m κ g₀ r₀ : ℝ} (hr : 0 < r) (hk₀ : 0 < κ) (ha₁ : 1 < c₀-r)
    (hg : 0 < g₀) (hr₀ : 0 < r₀)
    (N1 : ∀ c ∈ Icc (c₀-r) (c₀+r), ∀ p, |X (jacobian u p)-c| < r₀ →
      g₀ ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (hm : 0 < m)
    (N2 : ∀ c ∈ Icc (c₀-r) (c₀+r), ∀ p, |X (jacobian u p)-c| < r₀ →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    (ρ : ℝ → Measure Plane) [∀ c, IsFiniteMeasure (ρ c)]
    (len : ∀ c ∈ Icc (c₀-r) (c₀+r), ρ c = (μH[1] : Measure Plane).restrict (band8 u c))
    {L : ℝ} (hL : 0 < L) (total : ∀ c ∈ Icc (c₀-r) (c₀+r), (ρ c).real univ ≤ L)
    :
    let psi := fun _ : ℝ => psi8 u
    let alpha := fun _ : ℝ => alpha8 u
    let near := closest8 (fun x => X (jacobian u x))
    ∀ᶠ C : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
    ( ∀ c ∈ Icc (c₀-r) (c₀+r), 
      ∀ lam > (0:ℝ), MeasurableSet (low8 (alpha c) lam) ∧
        (ρ c).real (low8 (alpha c) lam) ≤ C*lam^κ) →
    ∃ Λ > (0:ℝ), ∃ η C₀ : ℝ, ∃ F > (0:ℝ), ∀ t > (0:ℝ), ∀ᶠ lam in 𝓝[>] (0:ℝ), ∀ᶠ γ in 𝓝[>] (0:ℝ),
      ∀ᶠ β in 𝓝[>] (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ Icc (c₀-r) (c₀+r), ∀ K, allowed u c K →
      (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε ∈ Ioo (0:ℝ) δ,
      (∫ p in released u K c ε \ farZone u c β, -Gc c (jacobian u p) ∂μ) ≤ (t+F*C)*ε ∧
      ∃ (π : Plane → Plane) (side : Plane → Bool) (axis8 : Plane → Plane),
        let T := tang8 u c ε β γ Λ K (alpha c) (near c)
        let bad := bad8 u c ε (high8 u c ε β γ K) T π (alpha c) lam
        (∀ ξ : ℝ, ξ < 1/2 → debit u c ε (nearPart u K c ξ ε β ∩ bad) ≤ t) ∧
        (∀ ξ : ℝ, ξ < 1/2 → ∀ E : Set Plane, MeasurableSet E →
          ∀ H ⊆ (nearPart u K c ξ ε β \ bad) ∩ cell, MapsTo π H E →
            debit u c ε H ≤ F*(ρ c).real E) ∧
        (∀ ξ : ℝ, ξ < 1/2 → ∀ p ∈ (nearPart u K c ξ ε β \ bad) ∩ cell,
          X (jacobian u (π p)) = c ∧ 4*ε < gap8 u c p ∧
          (p ∈ thin8 u c ε C₀ → π p = near c p) ∧
          (p ∉ thin8 u c ε C₀ →
          ∃ i j q, (p,q) ∈ class8 u c ε β γ C₀ Λ K (alpha c) (near c) i j ∧
          ‖axis8 p‖ = 1 ∧ dist (axis8 p) (rayDir p q) ≤ η*Real.sqrt (dy8 i) ∧
          p = π p + (if side p then dist p (π p) else -dist p (π p)) • axis8 p ∧
          m*(alpha c) (π p) ≤ (psi c) (π p) ∧ (psi c) (π p) ≤ C*(alpha c) (π p) ∧
          |gap8 u c p-(psi c) (π p)*dist p (π p)| ≤ (psi c) (π p)*dist p (π p)/10 ∧
          dist p (π p) ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p (π p) ≤ C*(alpha c) (π p)/Λ^2)) := by
  intro psi alpha near
  filter_upwards [postE4_reduction hu hs ha hp hr hk₀ ha₁ hg hr₀ N1 hm N2 ρ len hL total,
    E3proof hs ha hp (by linarith : c₀-r ≤ c₀+r) ha₁ hm hg hr₀ N1 N2] with C f g
  filter_upwards [f,g,eventually_gt_atTop (0:ℝ)] with R main h rp
  intro length
  apply main length
  filter_upwards [self_mem_nhdsWithin] with om₁ op
  have o₁ : 0 < om₁ := op
  filter_upwards [h,Ioo_mem_nhdsGT (Real.sqrt_pos.mpr o₁)] with η hη low
  have ep := low.1
  refine ⟨by nlinarith [Real.sq_sqrt o₁.le,low.2],?_⟩
  filter_upwards [hη] with Λ l
  filter_upwards [l] with om o
  filter_upwards [o] with om₂ t
  obtain ⟨B,hB,y⟩ := t
  refine ⟨B,hB,?_⟩
  filter_upwards [y,eventually_ge_atTop (Real.sqrt (4*R/η))] with C₀ j wide
  refine ⟨(div_le_iff₀ ep).mp (Real.sqrt_le_iff.mp wide).2,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ₀ gp
  filter_upwards [self_mem_nhdsWithin] with lam _
  filter_upwards [Ioo_mem_nhdsGT gp.1] with γ u₀
  refine ⟨u₀.2.le,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with β e
  obtain ⟨δ,hδ,r₁⟩ := j γ β (u₀.2.trans gp.2).le e.2
  refine ⟨δ,hδ,?_⟩
  intro c hc K hk reg ε he raw side axis P I
  intro π α nearest ν U A₁ Z T g₁ w₁ E3 dis ps hits cov sel
  have p := r₁ c hc K hk reg ε he (ρ c) π side axis P I (fun i j => hits i j true) sel
  refine ⟨p.1,p.2.1,?_⟩
  intro i j k l m hm n hn om on' eq d₁ d₂ dd
  exact Or.inr (p.2.2 i j k l m hm n hn om on' eq dd)
#print axioms stageEight
