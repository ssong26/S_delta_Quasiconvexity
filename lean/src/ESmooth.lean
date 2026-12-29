import EScale
open Filter Topology MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Morrey

theorem smooth_reduction (d : ℝ) (hd : 0 < d)
    (smoothK : ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ → ContDiff ℝ ∞ φ → X A < 1 →
      ∃ K : Set Plane, IsClosed K ∧ PerSet K ∧
        LipschitzOnWith (1+d).toNNReal (deform A φ) K ∧
        0 ≤ ∫ x in Kᶜ, Gc (1+d) (jacobian (deform A φ) x) ∂μ) :
    ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ →
      S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  apply S_reduction d hd
  suffices inner : ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ → X A < 1 →
      0 ≤ ∫ x, S d (A + jacobian φ x) ∂μ by
    exact fun A φ _ hl hp ha _ => interiorLimit d hd inner A φ hl hp ha
  intro A φ k hl hp lt
  apply limitNonneg d hd A φ (fun _ => A) (fun n => moll (kernel n) φ)
    tendsto_const_nhds (fun n => mollLip _ hl) (mollJac hl)
  intro n
  obtain ⟨K,hc,hk,hK,hG⟩ := smoothK A _ (mollLip (kernel n) hl) (mollPer _ hp) (mollSmooth _ hl) lt
  exact theorem1_periodic d hd A lt.le _ (mollLip _ hl) (mollPer _ hp) K hc hk hK hG
#print axioms smooth_reduction

