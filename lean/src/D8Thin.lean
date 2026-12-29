import PostA8
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem thinTangential8 {u : Plane → Plane} {K : Set Plane} {c ε β C₀ Λ C D κ : ℝ}
    {ρ : Measure Plane} [IsFiniteMeasure ρ] {α : Plane → ℝ} {near : Plane → Plane}
    (hl : 0 < Λ) (hd : 0 ≤ D)
    (length : ∀ t > (0:ℝ), MeasurableSet (low8 α t) ∧ ρ.real (low8 α t) ≤ C*t^κ)
    (thin : ∀ E : Set Plane, MeasurableSet E →
      ∀ H ⊆ drop8 u c ε β K ∩ thin8 u c ε C₀, MapsTo near H E →
        debit u c ε H ≤ D*ρ.real E)
    (i : ℕ) {H : Set Plane} (sub : H ⊆ drop8 u c ε β K ∩ thin8 u c ε C₀)
    (low : ∀ p ∈ H, α (near p) ≤ Λ*Real.sqrt (dy8 i)) :
    debit u c ε H ≤ D*C*Λ^κ*(dy8 i)^(κ/2) := by
  have pos : 0 < dy8 i := by unfold dy8;positivity
  obtain ⟨me,b⟩ := length (Λ*Real.sqrt (dy8 i)) (by positivity)
  refine ((thin _ me H sub (fun p m => low p m)).trans
    (mul_le_mul_of_nonneg_left b hd)).trans ?_
  rw [Real.mul_rpow hl.le (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul pos.le,
    show (1/2:ℝ)*κ = κ/2 by ring]
  exact le_of_eq (by ring)
#print axioms thinTangential8
