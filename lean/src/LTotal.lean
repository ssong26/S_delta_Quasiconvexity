import LCell
open Set Metric MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem rayTotal {E : Type*} [MeasurableSpace E] {ρ : Measure E} {L b α ψ : E → ℝ} {ξ t : ℝ}
    (hx : 0 ≤ ξ) (ht : 0 < t)
    (i₁ : Integrable (fun p => L p*b p*α p) ρ) (i₂ : Integrable (fun p => b p*α p) ρ)
    (pos : ∀ᵐ p ∂ρ, 0 < ψ p ∧ 0 ≤ L p ∧ 0 ≤ b p ∧ 0 ≤ α p) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ ε > (0:ℝ), ∀ g J : E → ℝ → ℝ,
    let R := fun p => depthCap η ξ ε (L p) (ψ p)
    let cost := fun p => ∫ r in (0:ℝ)..R p, g p r * J p r
    Integrable cost ρ →
    (∀ᵐ p ∂ρ, IntervalIntegrable (fun r => g p r*J p r) volume 0 (R p) ∧
      ∀ r ∈ Icc 0 (R p), g p r ≤ (1+η)*b p*ψ p*r ∧ 0 ≤ J p r ∧ J p r ≤ (1+η)*α p) →
    (∫ p, cost p ∂ρ)/ε ≤ (1/2+ξ)*(∫ p, L p*b p*α p ∂ρ)+t := by
  filter_upwards [rayLimit (ξ := ξ) (A := ∫ p, L p*b p*α p ∂ρ)
    (B := ∫ p, b p*α p ∂ρ) ht,self_mem_nhdsWithin] with η h m
  have hn : 0 < η := m
  intro ε he g J R cost ic bound
  let C := (1+η)^3*(1/2+ξ)*ε
  have q := i₁.add (i₂.const_mul η)
  apply (div_le_iff₀ he).2
  refine (integral_mono_ae ic (q.const_mul C) ?_).trans ?_
  · filter_upwards [pos,bound] with p v w
    obtain ⟨hp,hl,hb,ha⟩ := v
    exact (rayDebit hp he.le hx hn.le hl hb ha (g p) (J p) w.1 w.2).trans_eq
      (by simp only [Pi.add_apply]; unfold C; ring)
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add i₁ (i₂.const_mul η),integral_const_mul]
    unfold C
    linarith only [mul_le_mul_of_nonneg_right h he.le]
#print axioms rayTotal


