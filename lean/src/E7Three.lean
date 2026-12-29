import NormalEight
import E7
import ECOne
open Filter Topology MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Morrey
set_option maxHeartbeats 2200000 in
theorem E7_three_reduction (d : ℝ) (hd : 0 < d) (D : Set (Mat × (Plane → Plane)))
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
            L * ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ)))
    (thm5 : ∀ A φ, (A,φ) ∈ D → X A < 1 → Periodic2 φ → ContDiff ℝ ∞ φ →
      ∀ c > 1, (
    (∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      g ≤ X (jacobian (deform A φ) p) - |Y (jacobian (deform A φ) p)|) ∧
    (∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖) ∧
    (∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ {x : Plane | ∀ i, x i ∈ Ico (0:ℝ) 1} | X (jacobian (deform A φ) p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian (deform A φ) p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ))) →
      volume {p : Plane | X (jacobian (deform A φ) p) = c} = 0 → ∀ K,
      allowed (deform A φ) c K → score (deform A φ) c K = bestH (deform A φ) c →
      (∀ p ∈ K, X (jacobian (deform A φ) p) ≤ c) →
      ∀ ξ : ℝ, 0 < ξ → ξ < 1/2 → ∀ η : ℝ, 0 < η →
        ∀ᶠ ε in 𝓝[>] (0:ℝ),
          lossK (deform A φ) c K (cutB (deform A φ) K c ξ ε) / ε ≤
          (1+2*ξ)*outsideGain (deform A φ) c K + η) :
    ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ →
      S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  refine E7_reduction d hd D dense finite ?_ thm5
  intro A φ _ ha per sm c hc data
  have hs : ContDiff ℝ ∞ (deform A φ) := (action A).contDiff.add sm
  have hp := deformPer A per
  obtain ⟨k,hu⟩ := affinePeriodicLip (hs.of_le (by simp)) hp
  obtain ⟨r,hr,m,hm,C,hC,Λ,hΛ,η,C₀,F,hF,out⟩ :=
    normalEight hu hs ha.le hp hc data.1 data.2.1 data.2.2
  obtain ⟨lam,l⟩ := (out 1 one_pos).exists
  obtain ⟨γ,g⟩ := l.exists
  obtain ⟨β,b,p⟩ := (g.and self_mem_nhdsWithin).exists
  obtain ⟨δ,hδ,e⟩ := b
  exact ⟨β,p,r,hr,1+F*C,δ,hδ,fun y hy K hk reg ε he hw => (e y hy K hk reg ε ⟨he,hw⟩).1⟩
#print axioms E7_three_reduction
