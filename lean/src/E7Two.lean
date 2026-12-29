import MThmFive
import E7Three
open scoped ContDiff
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
theorem E7_two_reduction (d : ℝ) (hd : 0 < d) (D : Set (Mat × (Plane → Plane)))
    (dense : ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ → ContDiff ℝ ∞ φ → X A < 1 →
      ∃ (B : ℕ → Mat) (ψ : ℕ → Plane → Plane) (M : NNReal),
        Tendsto B atTop (𝓝 A) ∧
        (∀ n, (B n,ψ n) ∈ D ∧ X (B n) < 1 ∧ LipschitzWith M (ψ n) ∧
          Periodic2 (ψ n) ∧ ContDiff ℝ ∞ (ψ n)) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => jacobian (ψ n) x) atTop (𝓝 (jacobian φ x)))

    (finite : ∀ A φ, (A,φ) ∈ D → ∀ a b : ℝ, 1 < a → a < b →
      ∃ F : Finset ℝ, ∀ c ∈ Icc a b, c ∉ F →
    (∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      g ≤ X (jacobian (deform A φ) p) - |Y (jacobian (deform A φ) p)|) ∧
    (∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖) ∧
    (∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ {x : Plane | ∀ i, x i ∈ Ico (0:ℝ) 1} | X (jacobian (deform A φ) p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian (deform A φ) p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ))) :
    ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ →
      S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  refine E7_three_reduction d hd D dense finite ?_
  intro A φ _ strictA per sm c hc data null K hk opt reg ξ hξ hξ' η hη
  have hs : ContDiff ℝ ∞ (deform A φ) := (action A).contDiff.add sm
  have hp := deformPer A per
  obtain ⟨k,hu⟩ := affinePeriodicLip (hs.of_le (by simp)) hp
  obtain ⟨v,hv,eq,pv⟩ := periodicExtension A strictA.le c.toNNReal (by rwa [Real.one_lt_toNNReal]) K hk.2.1 _ hp hk.2.2
  exact (thm5_full hu hs strictA hp hc hk opt null data.1 data.2.1 data.2.2 reg hv pv eq hξ hξ').2.2 η hη
#print axioms E7_two_reduction
