import EightUniform
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem interfaces8_reduction {u : Plane → Plane} {c₀ r C m : ℝ} (hr : 0 < r)
    (ρ : ℝ → Measure Plane) (alpha psi : ℝ → Plane → ℝ) (near : ℝ → Plane → Plane)
    (h : 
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
          dist p (π p) ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p (π p) ≤ C*(alpha c) (π p)/Λ^2))) :
    (∃ β > 0, ∃ r' > 0, ∃ B : ℝ, ∃ δ > 0, ∀ c ∈ Icc (c₀-r') (c₀+r'), ∀ K,
      allowed u c K → (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε : ℝ, 0 < ε → ε < δ →
      (∫ p in released u K c ε \ {p | X (jacobian u p) ≤ c-β}, -Gc c (jacobian u p) ∂μ) ≤ B*ε) ∧
    (∀ K, allowed u c₀ K → (∀ p ∈ K, X (jacobian u p) ≤ c₀) → ∀ ξ : ℝ, ξ < 1/2 →
      ∃ F > (0:ℝ), ∃ (b : ℝ → ℝ) (B : ℝ → ℝ → Set Plane) (π : ℝ → ℝ → Plane → Plane),
      (∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
        debit u c₀ ε (nearPart u K c₀ ξ ε (Real.exp (b t)) ∩ B t ε) ≤ t) ∧
      ∀ t > 0, ∀ E : Set Plane, MeasurableSet E → ∀ᶠ ε in 𝓝[>] (0:ℝ),
        ∀ H ⊆ (nearPart u K c₀ ξ ε (Real.exp (b t)) \ B t ε) ∩ cell, MapsTo (π t ε) H E →
          debit u c₀ ε H ≤ F*(ρ c₀).real E) := by
  obtain ⟨Λ,_,η,C₀,F,hF,z⟩ := h
  have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  constructor
  · obtain ⟨lam,a⟩ := (z 1 one_pos).exists
    obtain ⟨γ,g⟩ := a.exists
    obtain ⟨β,⟨δ,hd,j⟩,hb⟩ := (g.and pos).exists
    exact ⟨β,hb,r,hr,1+F*C,δ,hd,fun c hc K hk reg ε he l => (j c hc K hk reg ε ⟨he,l⟩).1⟩
  intro K hk reg ξ hx
  have k (t : ℝ) : ∃ b : ℝ, ∃ (B : ℝ → Set Plane) (π : ℝ → Plane → Plane), 0 < t →
      ∀ᶠ ε in 𝓝[>] (0:ℝ),
        debit u c₀ ε (nearPart u K c₀ ξ ε (Real.exp b) ∩ B ε) ≤ t ∧
        ∀ E : Set Plane, MeasurableSet E →
          ∀ H ⊆ (nearPart u K c₀ ξ ε (Real.exp b) \ B ε) ∩ cell, MapsTo (π ε) H E →
            debit u c₀ ε H ≤ F*(ρ c₀).real E := by
    by_cases ht : 0 < t
    · obtain ⟨lam,a⟩ := (z t ht).exists
      obtain ⟨γ,g⟩ := a.exists
      obtain ⟨β,⟨δ,hd,j⟩,hb⟩ := (g.and pos).exists
      have l (ε : ℝ) (e : ε ∈ Ioo 0 δ) :=
        (j c₀ ⟨by linarith,by linarith⟩ K hk reg ε e).2
      choose! π side axis8 v using l
      refine ⟨Real.log β,fun ε => bad8 u c₀ ε (high8 u c₀ ε β γ K)
        (tang8 u c₀ ε β γ Λ K (alpha c₀) (near c₀)) (π ε) (alpha c₀) lam,π,?_⟩
      intro _
      rw [Real.exp_log hb]
      filter_upwards [Ioo_mem_nhdsGT hd] with ε e
      exact ⟨(v ε e).1 ξ hx,(v ε e).2.1 ξ hx⟩
    · exact ⟨0,fun _ => ∅,fun _ => id,fun l => (ht l).elim⟩
  choose b B π h using k
  exact ⟨F,hF,b,B,π,fun t ht => (h t ht).mono fun _ j => j.1,
    fun t ht E m => (h t ht).mono fun _ j => j.2 E m⟩
#print axioms interfaces8_reduction


