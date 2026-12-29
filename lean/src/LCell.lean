import LHit
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
theorem nearBCell {u : Plane → Plane} {K S P U : Set Plane} {c γ a R C C₁ t ξ : ℝ}
    {ρ : Measure Plane} (hs : ContDiff ℝ ∞ u) (hk : allowed u c K) (hc : 1 < c)
    (k : IsCompact S) (ha : 0 < a) (hR : 0 < R) (op : IsOpen U)
    (sub : partnerSet u K (S ∩ K) c (-1) γ ∪ partnerSet u K (S ∩ K) c 1 γ ⊆ U)
    (m : MeasurableSet (U \ P)) (small : C * ρ.real (U \ P) ≤ t) :
    ∃ δ > (0:ℝ), ∀ β : ℝ, ∀ B : ℝ → Set Plane, ∀ π₀ π₁ : ℝ → Plane → Plane,
    ∀ d : ℝ → Plane → ℝ,
    (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ (nearPart u K c ξ ε β \ B ε) ∩ cell,
      p ∈ closedBall 0 R ∧ π₁ ε p ∈ S ∧ dist p (π₁ ε p) ≤ δ ∧ 0 ≤ d ε p ∧
      dist p (π₀ ε p) ≤ d ε p ∧ dist p (π₁ ε p) ≤ (C₁-1)*d ε p ∧
      ∃ q ∈ K ∩ closedBall 0 R, a ≤ dist p q ∧ slack u c p q < ε*dist p q ∧ tilt u c p q ≤ γ) →
    (∀ E : Set Plane, MeasurableSet E → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ H : Set Plane,
        H ⊆ (nearPart u K c ξ ε β \ B ε) ∩ cell → MapsTo (π₁ ε) H E →
        debit u c ε H ≤ C * ρ.real E) →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε
      ((nearPart u K c ξ ε β \ B ε) ∩ missed P (π₀ ε) (d ε) C₁) ≤ t := by
  obtain ⟨b,hb,e,he,h⟩ := hit hs hk hc k ha hR op sub
  refine ⟨b/2,by positivity,?_⟩
  intro β B π₀ π₁ d geom perSigma
  filter_upwards [geom,perSigma _ m,Ioo_mem_nhdsGT he] with ε g f he'
  rw [debitCell]
  refine (f (((nearPart u K c ξ ε β \ B ε) ∩ missed P (π₀ ε) (d ε) C₁) ∩ cell) (fun _ x => ⟨x.1.1,x.2⟩) ?_).trans small
  intro p hp
  obtain ⟨r,s,w,l,o,y,q,mq,i,j,z⟩ := g p ⟨hp.1.1,hp.2⟩
  obtain ⟨u₁,u₂⟩ := h (b/2) ε (by linarith) he'.1 he'.2 p ⟨hp.1.1.1.1.1,r⟩ q mq
    _ s w i j z _ _ _ l o y
  exact ⟨u₁,fun n => u₂.not_gt (hp.1.2 _ n)⟩
#print axioms nearBCell

