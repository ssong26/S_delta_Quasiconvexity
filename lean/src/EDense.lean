import ELeft
import ESmooth
open Filter Topology MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Morrey
theorem rateNonneg {u : Plane → Plane} {k : NNReal} {A : Mat}
    (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hA : ∀ a b : ℝ, 1 < a → a < b → ∃ E : Finset ℝ,
      ∀ x ∈ Ioo a b, x ∉ E → localA (rate u) x)
    (hB : ∀ᵐ x ∂volume, 1 < x → slopeB (rate u) x)
    (c : ℝ) (hc : 1 < c) : 0 ≤ bestH u c := by
  let b := max (c+1) (k:ℝ)
  have cb : c < b := lt_max_of_lt_left (by linarith)
  have bp : 0 < b := by linarith
  have ok : allowed u b univ := by
    refine ⟨isClosed_univ,fun _ _ _ => trivial,hu.lipschitzOnWith.weaken ?_⟩
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ bp.le]
    exact le_max_right _ _
  have z : 0 ≤ bestH u b := by
    have h : score u b univ ≤ bestH u b := le_csSup (scoreBound hu b) ⟨_,ok,rfl⟩
    simpa [score] using h
  obtain ⟨E,e⟩ := hA c b hc cb
  have l := antiFinite (rate u) E (fun _ => upperH hu ha hp) (fun _ => lowerH hu ha hp) hc cb
    (fun x hx he => regularOfAB (e x hx he) hB (hc.trans hx.1))
  have v : 0 ≤ bestH u c / c := (div_nonneg z bp.le).trans l
  simpa using (le_div_iff₀ (by linarith : 0 < c)).mp v

theorem dense_reduction (d : ℝ) (hd : 0 < d) (D : Set (Mat × (Plane → Plane)))
    (dense : ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ → ContDiff ℝ ∞ φ → X A < 1 →
      ∃ (B : ℕ → Mat) (ψ : ℕ → Plane → Plane) (M : NNReal),
        Tendsto B atTop (𝓝 A) ∧
        (∀ n, (B n,ψ n) ∈ D ∧ X (B n) < 1 ∧ LipschitzWith M (ψ n) ∧
          Periodic2 (ψ n) ∧ ContDiff ℝ ∞ (ψ n)) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => jacobian (ψ n) x) atTop (𝓝 (jacobian φ x)))
    (hA : ∀ (A : Mat) (φ : Plane → Plane), (A,φ) ∈ D →
      ∀ a b : ℝ, 1 < a → a < b → ∃ E : Finset ℝ,
        ∀ x ∈ Ioo a b, x ∉ E → localA (rate (deform A φ)) x)
    (hB : ∀ (A : Mat) (φ : Plane → Plane), (A,φ) ∈ D →
      ∀ᵐ x ∂volume, 1 < x → slopeB (rate (deform A φ)) x) :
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
  obtain ⟨B,ψ,M,hb,hψ,hj⟩ := dense A _ (mollLip (kernel n) hl) (mollPer _ hp) (mollSmooth _ hl) lt
  apply limitNonneg d hd A _ B ψ hb (fun i => (hψ i).2.2.1) hj
  intro i
  obtain ⟨m,l,h,p,_⟩ := hψ i
  have hu : LipschitzWith (‖action (B i)‖₊ + M) (deform (B i) (ψ i)) :=
    (action (B i)).lipschitzWith.add h
  have hc : 1 < 1+d := by linarith
  obtain ⟨K,hk,e⟩ := attainH hu l.le (deformPer _ p) hc
  have z := rateNonneg hu l.le (deformPer _ p) (hA _ _ m) (hB _ _ m) _ hc
  exact theorem1_periodic d hd _ l.le _ h p K hk.1 hk.2.1 hk.2.2 (z.trans_eq e.symm)
#print axioms rateNonneg
#print axioms dense_reduction


