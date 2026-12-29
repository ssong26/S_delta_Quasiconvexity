import LLoss
import LJac
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
def rayPrice (u : Plane → Plane) (c : ℝ) (σ τ : ℝ → Plane) (w r : ℝ) :=
  max 0 (-Gc c (jacobian u (σ w + r • τ w)))
def rayWeight (σ τ : ℝ → Plane) (w r : ℝ) :=
  |(fderiv ℝ (rayMap σ τ) (pair w r)).det|
def rayAlpha (σ τ : ℝ → Plane) (w : ℝ) := |areaSign 0 (deriv σ w) (τ w)|
def rayPsi (u : Plane → Plane) (σ τ : ℝ → Plane) (w : ℝ) :=
  -fderiv ℝ (fun p => X (jacobian u p)) (σ w) (τ w)

set_option maxHeartbeats 500000 in
theorem rayEnvelope {u : Plane → Plane} {c m M ξ t : ℝ} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < c) (hm : 0 < m) (hM : 0 < M)
    (hx : 0 ≤ ξ) (ht : 0 < t) {σ τ : ℝ → Plane} {L : ℝ → ℝ} {ρ : Measure ℝ}
    (chart : ∀ᵐ w ∂ρ, σ w ∈ S ∧ ‖τ w‖ = 1 ∧ DifferentiableAt ℝ σ w ∧
      DifferentiableAt ℝ τ w ∧ m ≤ rayPsi u σ τ w ∧ m ≤ rayAlpha σ τ w ∧
      |areaSign 0 (deriv τ w) (τ w)| ≤ M ∧ L w ∈ Icc 0 M)
    (i₁ : Integrable (fun w => L w*(Y (jacobian u (σ w))+c)*rayAlpha σ τ w) ρ)
    (i₂ : Integrable (fun w => (Y (jacobian u (σ w))+c)*rayAlpha σ τ w) ρ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let R := fun w => depthCap η ξ ε (L w) (rayPsi u σ τ w)
      let cost := fun w => ∫ r in (0:ℝ)..R w, rayPrice u c σ τ w r * rayWeight σ τ w r
      Integrable cost ρ → (∫ w, cost w ∂ρ)/ε ≤
        (1/2+ξ)*(∫ w, L w*(Y (jacobian u (σ w))+c)*rayAlpha σ τ w ∂ρ)+t := by
  have b (w) (h : σ w ∈ S) : 0 < Y (jacobian u (σ w))+c := by
    linarith [(abs_lt.mp (gap _ h)).1]
  have pos : ∀ᵐ w ∂ρ, 0 < rayPsi u σ τ w ∧ 0 ≤ L w ∧
      0 ≤ Y (jacobian u (σ w))+c ∧ 0 ≤ rayAlpha σ τ w := by
    filter_upwards [chart] with w a
    exact ⟨hm.trans_le a.2.2.2.2.1,a.2.2.2.2.2.2.2.1,(b w a.1).le,abs_nonneg _⟩
  filter_upwards [rayTotal hx ht i₁ i₂ pos,self_mem_nhdsWithin] with η h hn
  have n : 0 < η := hn
  obtain ⟨δ,hd,f⟩ := rayLoss hs k lev gap hm n
  filter_upwards [capSmall hx n hm hM.le (lt_min hd (show 0 < η*m/M by positivity)),
    self_mem_nhdsWithin] with ε e he
  intro R cost i
  refine h ε he (rayPrice u c σ τ) (rayWeight σ τ) i ?_
  filter_upwards [chart] with w a
  obtain ⟨s,j,d,v,p,l,z,r⟩ := a
  have g (x) : rayWeight σ τ w x =
      |areaSign 0 (deriv σ w) (τ w) + x*areaSign 0 (deriv τ w) (τ w)| :=
    congrArg abs (rayJac d.hasDerivAt v.hasDerivAt x).2
  constructor
  · have cg : Continuous (rayWeight σ τ w) := by
      rw [funext g]; fun_prop
    have cj := jacSmooth (u := u) (hs.of_le (by simp))
    have cc : Continuous (fun x : ℝ => Gc c (jacobian u (σ w+x • τ w))) :=
      gcC.comp (f := fun x : ℝ => (c,jacobian u (σ w+x • τ w))) (by fun_prop)
    have cp : Continuous (rayPrice u c σ τ w) := (continuous_const (y := (0:ℝ))).max cc.neg
    exact (cp.mul cg).intervalIntegrable _ _
  intro x h₀
  obtain ⟨d₁,d₂⟩ := le_min_iff.mp (h₀.2.trans (e _ _ r.1 r.2 p))
  refine ⟨max_le ?_ (f _ s _ j x ⟨h₀.1,d₁⟩ p),abs_nonneg _,rayJacBound d.hasDerivAt v.hasDerivAt h₀.1 ?_⟩
  · have q := hm.trans_le p
    have y := b w s
    have x₀ := h₀.1
    positivity
  · exact (mul_le_mul_of_nonneg_left z h₀.1).trans (((le_div_iff₀ hM).mp d₂).trans
      (mul_le_mul_of_nonneg_left l n.le))
#print axioms rayEnvelope


