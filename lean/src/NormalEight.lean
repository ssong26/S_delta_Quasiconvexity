import StageEight
import BandLength8
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def curveMeasure8 (u : Plane → Plane) (c : ℝ) :=
  (μH[1] : Measure Plane).restrict (band8 u c)

set_option maxHeartbeats 3000000 in
theorem normalEight {u : Plane → Plane} {A : Mat} {c₀ : ℝ} {k : NNReal}
    (hu : LipschitzWith k u) (hs : ContDiff ℝ ∞ u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c₀)
    (N1 : ∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian u p) - c₀| < r →
      g ≤ X (jacobian u p) - |Y (jacobian u p)|)
    (N2 : ∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian u p) - c₀| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    (N3 : ∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c₀| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ unitTile | X (jacobian u p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian u p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian u x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian u x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ)) :
    ∃ r > (0:ℝ), ∃ m > (0:ℝ), ∃ C > (0:ℝ),
    let psi := fun _ : ℝ => psi8 u
    let alpha := fun _ : ℝ => alpha8 u
    let near := closest8 (fun x => X (jacobian u x))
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
            debit u c ε H ≤ F*(curveMeasure8 u c).real E) ∧
        (∀ ξ : ℝ, ξ < 1/2 → ∀ p ∈ (nearPart u K c ξ ε β \ bad) ∩ cell,
          X (jacobian u (π p)) = c ∧ 4*ε < gap8 u c p ∧
          (p ∈ thin8 u c ε C₀ → π p = near c p) ∧
          (p ∉ thin8 u c ε C₀ →
          ∃ i j q, (p,q) ∈ class8 u c ε β γ C₀ Λ K (alpha c) (near c) i j ∧
          ‖axis8 p‖ = 1 ∧ dist (axis8 p) (rayDir p q) ≤ η*Real.sqrt (dy8 i) ∧
          p = π p + (if side p then dist p (π p) else -dist p (π p)) • axis8 p ∧
          m*(alpha c) (π p) ≤ (psi c) (π p) ∧ (psi c) (π p) ≤ C*(alpha c) (π p) ∧
          |gap8 u c p-(psi c) (π p)*dist p (π p)| ≤ (psi c) (π p)*dist p (π p)/10 ∧
          dist p (π p) ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p (π p) ≤ C*(alpha c) (π p)/Λ^2)) := by
  classical
  obtain ⟨g,hg,r₁,h₁,n₁⟩ := N1
  obtain ⟨m,hm,r₂,h₂,n₂⟩ := N2
  obtain ⟨B,hB,κ,hκ,r₃,h₃,n₃⟩ := N3
  let r := min (min ((c₀-1)/2) (r₃/2)) (min (r₁/3) (r₂/3))
  have hr : 0 < r := by unfold r;have : 0 < c₀-1 := by linarith
                        positivity
  have a : 1 < c₀-r := by
    have l : r ≤ (c₀-1)/2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  let J := Icc (c₀-r) (c₀+r)
  have close (c) (h : c ∈ J) : |c-c₀| ≤ r := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have near (c) (h : c ∈ J) (p) (l : |X (jacobian u p)-c| < r) :
      |X (jacobian u p)-c₀| < r₁ ∧ |X (jacobian u p)-c₀| < r₂ := by
    have b := abs_sub_le (X (jacobian u p)) c c₀
    have i : r ≤ r₁/3 := le_trans (min_le_right _ _) (min_le_left _ _)
    have j : r ≤ r₂/3 := le_trans (min_le_right _ _) (min_le_right _ _)
    constructor <;> linarith [close c h]
  let L := (tileRange8.card:ℝ)*B
  have lp : 0 ≤ L := by unfold L;positivity
  have cost (c) (h : c ∈ J) :
      μH[1] (band8 u c) ≤ ENNReal.ofReal L ∧
      ∀ t > (0:ℝ), μH[1] (low8 (alpha8 u) t ∩ band8 u c) ≤ ENNReal.ofReal (L*t^κ) := by
    have v : r ≤ r₃/2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have j (s) (x : s ∈ band8 u c) := near c h s
      (show |X (jacobian u s)-c| < r by rw [show X (jacobian u s) = c from x.2,sub_self,abs_zero];exact hr)
    exact bandLength8 hs hp hB (fun s x => by linarith [n₁ s (j s x).1])
      (fun s x => hm.trans_le (n₂ s (j s x).2)) (n₃ c (by linarith [close c h]))
  let ρ := fun c => if c ∈ J then curveMeasure8 u c else 0
  have len (c) (h : c ∈ J) : ρ c = curveMeasure8 u c := by simp [ρ,h]
  have tot (c) (h : c ∈ J) : ρ c univ ≤ ENNReal.ofReal L := by
    rw [len c h,curveMeasure8,Measure.restrict_apply_univ]
    exact (cost c h).1
  letI : ∀ c, IsFiniteMeasure (ρ c) := fun c => by
    by_cases h : c ∈ J
    · exact ⟨(tot c h).trans_lt ENNReal.ofReal_lt_top⟩
    · simp [ρ,h];infer_instance
  have all (c) (h : c ∈ J) : (ρ c).real univ ≤ L+1 := by
    have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top (tot c h)
    rw [ENNReal.toReal_ofReal lp] at q
    exact q.trans (by linarith)
  have main := stageEight hu hs ha hp hr hκ.1 a hg hr
    (fun c h p l => n₁ p (near c h p l).1) hm
    (fun c h p l => n₂ p (near c h p l).2) ρ len (by positivity : 0 < L+1) all
  obtain ⟨C,v,cl,cp⟩ := (main.and ((eventually_ge_atTop L).and (eventually_gt_atTop (0:ℝ)))).exists
  obtain ⟨R,run⟩ := v.exists
  have low (c) (h : c ∈ J) (t : ℝ) (ht : 0 < t) :
      MeasurableSet (low8 (alpha8 u) t) ∧ (ρ c).real (low8 (alpha8 u) t) ≤ C*t^κ := by
    have me : MeasurableSet (low8 (alpha8 u) t) := measurableSet_le (alphaMeas8 hs) measurable_const
    refine ⟨me,?_⟩
    rw [Measure.real,len c h,curveMeasure8,Measure.restrict_apply me]
    have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((cost c h).2 t ht)
    rw [ENNReal.toReal_ofReal (by positivity)] at q
    exact q.trans (mul_le_mul_of_nonneg_right cl (by positivity))
  obtain ⟨Λ,hΛ,η,C₀,F,hF,out⟩ := run low
  refine ⟨r,hr,m,hm,C,cp,?_⟩
  intro psi alpha nearest
  refine ⟨Λ,hΛ,η,C₀,F,hF,?_⟩
  intro t ht
  filter_upwards [out t ht] with lam l
  filter_upwards [l] with γ j
  filter_upwards [j] with β b
  obtain ⟨δ,hd,e⟩ := b
  refine ⟨δ,hd,?_⟩
  intro c h K hk reg ε he
  have y := e c h K hk reg ε he
  rw [len c h] at y
  exact y
#print axioms normalEight
