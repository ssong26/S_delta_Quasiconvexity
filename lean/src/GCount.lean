import GMono
import E7Two
open Filter Topology MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Morrey
theorem rateCount {u : Plane → Plane} {k : NNReal} {A : Mat}
    (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hA : ∃ E : Set ℝ, E.Countable ∧ ∀ x > 1, x ∉ E → localA (rate u) x)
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
  obtain ⟨E,cE,e⟩ := hA
  have l := antiCountable (rate u) cE (fun _ => upperH hu ha hp) (fun _ => lowerH hu ha hp) hc cb
    (fun x hx he => regularOfAB (e x (hc.trans hx.1) he) hB (hc.trans hx.1))
  have v : 0 ≤ bestH u c / c := (div_nonneg z bp.le).trans l
  simpa using (le_div_iff₀ (by linarith : 0 < c)).mp v

theorem denseCount (d : ℝ) (hd : 0 < d) (D : Set (Mat × (Plane → Plane)))
    (dense : ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ → ContDiff ℝ ∞ φ → X A < 1 →
      ∃ (B : ℕ → Mat) (ψ : ℕ → Plane → Plane) (M : NNReal),
        Tendsto B atTop (𝓝 A) ∧
        (∀ n, (B n,ψ n) ∈ D ∧ X (B n) < 1 ∧ LipschitzWith M (ψ n) ∧
          Periodic2 (ψ n) ∧ ContDiff ℝ ∞ (ψ n)) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => jacobian (ψ n) x) atTop (𝓝 (jacobian φ x)))
    (hA : ∀ (A : Mat) (φ : Plane → Plane), (A,φ) ∈ D →
      ∃ E : Set ℝ, E.Countable ∧ ∀ x > 1, x ∉ E → localA (rate (deform A φ)) x)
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
  have z := rateCount hu l.le (deformPer _ p) (hA _ _ m) (hB _ _ m) _ hc
  exact theorem1_periodic d hd _ l.le _ h p K hk.1 hk.2.1 hk.2.2 (z.trans_eq e.symm)

/-- N1, N2 and N3 of the manuscript at the level `c` -/
def goodLevel (u : Plane → Plane) (c : ℝ) : Prop :=
    (∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian u p) - c| < r →
      g ≤ X (jacobian u p) - |Y (jacobian u p)|) ∧
    (∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian u p) - c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) ∧
    (∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ {x : Plane | ∀ i, x i ∈ Ico (0:ℝ) 1} | X (jacobian u p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian u p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian u x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian u x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ))

set_option maxHeartbeats 1000000 in
/-- the main theorem from a dense class with countably many exceptional levels -/
theorem countReduction (d : ℝ) (hd : 0 < d)
    (dense : ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ → ContDiff ℝ ∞ φ → X A < 1 →
      ∃ (ψ : ℕ → Plane → Plane) (M : NNReal),
        (∀ n, (∃ E : Set ℝ, E.Countable ∧ ∀ c > 1, c ∉ E → goodLevel (deform A (ψ n)) c) ∧
          LipschitzWith M (ψ n) ∧ Periodic2 (ψ n) ∧ ContDiff ℝ ∞ (ψ n)) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => jacobian (ψ n) x) atTop (𝓝 (jacobian φ x))) :
    ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal}, LipschitzWith k φ → Periodic2 φ →
      S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  let D := {z : Mat × (Plane → Plane) | X z.1 < 1 ∧ Periodic2 z.2 ∧ ContDiff ℝ ∞ z.2 ∧
    ∃ E : Set ℝ, E.Countable ∧ ∀ c > 1, c ∉ E → goodLevel (deform z.1 z.2) c}
  refine denseCount d hd D ?_ ?_ ?_
  · intro A φ k hl hp hs hx
    obtain ⟨ψ,M,a,b⟩ := dense A φ hl hp hs hx
    exact ⟨fun _ => A,ψ,M,tendsto_const_nhds,
      fun n => ⟨⟨hx,(a n).2.2.1,(a n).2.2.2,(a n).1⟩,hx,(a n).2.1,(a n).2.2.1,(a n).2.2.2⟩,b⟩
  · rintro A φ ⟨ha,per,sm,E,cE,good⟩
    refine ⟨E,cE,fun c hc he => ?_⟩
    have data := good c hc he
    have hs : ContDiff ℝ ∞ (deform A φ) := (action A).contDiff.add sm
    have hp := deformPer A per
    obtain ⟨k,hu⟩ := affinePeriodicLip (hs.of_le (by simp)) hp
    obtain ⟨r,hr,m,hm,C,hC,Λ,hΛ,η,C₀,F,hF,out⟩ :=
      normalEight hu hs ha.le hp hc data.1 data.2.1 data.2.2
    obtain ⟨lam,l⟩ := (out 1 one_pos).exists
    obtain ⟨γ,g⟩ := l.exists
    obtain ⟨β,b,p⟩ := (g.and self_mem_nhdsWithin).exists
    obtain ⟨δ,hδ,e⟩ := b
    exact nearSlope hu ha.le hp (hs.of_le (by simp)) hc
      ⟨β,p,r,hr,1+F*C,δ,hδ,fun y hy K hk reg ε he hw => (e y hy K hk reg ε ⟨he,hw⟩).1⟩
  · rintro A φ ⟨ha,per,sm,E,cE,good⟩
    have hs : ContDiff ℝ ∞ (deform A φ) := (action A).contDiff.add sm
    have hs1 : ContDiff ℝ 1 (deform A φ) := hs.of_le (by simp)
    have hp := deformPer A per
    obtain ⟨k,hu⟩ := affinePeriodicLip hs1 hp
    have ae : ∀ᵐ c ∂(volume : Measure ℝ), c ∉ E := measure_eq_zero_iff_ae_notMem.mp (cE.measure_zero _)
    filter_upwards [ae,levelsAE hs1 hp] with c he levelNull hc
    have data := good c hc he
    obtain ⟨K,hk,e,g⟩ := bestRegular hu ha.le hp hs1 hc
    refine sharpSlope hu ha.le hp hc hk e ?_
    intro ξ hξ hξ' η hη
    obtain ⟨v,hv,eq,pv⟩ := periodicExtension A ha.le c.toNNReal (by rwa [Real.one_lt_toNNReal]) K hk.2.1 _ hp hk.2.2
    exact (thm5_full hu hs ha hp hc hk e levelNull data.1 data.2.1 data.2.2 g hv pv eq hξ hξ').2.2 η hη
#print axioms countReduction
