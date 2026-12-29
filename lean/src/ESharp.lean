import EDrop
open Filter Topology Set MeasureTheory
noncomputable section
namespace Morrey

theorem farSecond {ξ L : ℝ} (hξ : 0 < ξ) (hL : 0 < L)
    {a b d err : ℝ → ℝ}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 L)) (hb : Tendsto b (𝓝[>] 0) (𝓝 L))
    (hd : Tendsto d (𝓝[>] 0) (𝓝 L)) (he : Tendsto err (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*d ε < (1/2+ξ)*ε*a ε + (1/2+ξ)*ε*b ε - ε*err ε := by
  have h := hd.eventually_lt (((ha.const_mul (1/2+ξ)).add
    (hb.const_mul (1/2+ξ))).sub he) (by nlinarith : L < (1/2+ξ)*L+(1/2+ξ)*L-0)
  filter_upwards [h,self_mem_nhdsWithin] with ε l p
  have pos : 0 < ε := p
  linarith [mul_lt_mul_of_pos_left l pos]

theorem nearSecond {ξ L₀ ν γ C : ℝ} (hl : 0 < L₀)
    (hn : C*ν < ξ*L₀^2/2) (hg : C*Real.sqrt γ < ξ*L₀/2)
    {err : ℝ → ℝ} (he : Tendsto err (𝓝[>] 0) (𝓝 0)) (hξ : 0 < ξ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ L ≥ L₀,
      ε*L < (1+2*ξ)*ε*L-C*(ν/L₀^2+Real.sqrt γ/L₀)*ε*L-ε*err ε := by
  have h : C*(ν/L₀^2+Real.sqrt γ/L₀) < ξ := by
    rw [mul_add,← mul_div_assoc,← mul_div_assoc]
    have a : C*ν/L₀^2 < ξ/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have b : C*Real.sqrt γ/L₀ < ξ/2 := (div_lt_iff₀ hl).mpr (by linarith)
    linarith
  filter_upwards [he.eventually (gt_mem_nhds (mul_pos hξ hl)),self_mem_nhdsWithin] with ε l p
  intro L hL
  have pos : 0 < ε := p
  have b := mul_lt_mul_of_pos_right h (hl.trans_le hL)
  have a := l.trans_le (mul_le_mul_of_nonneg_left hL hξ.le)
  linarith [mul_lt_mul_of_pos_left b pos,mul_lt_mul_of_pos_left a pos]

theorem sharpSlope {u : Plane → Plane} {k : NNReal} {A : Mat} {c : ℝ} {K : Set Plane}
    (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c)
    (hk : allowed u c K) (opt : score u c K = bestH u c)
    (thm5 : ∀ ξ : ℝ, 0 < ξ → ξ < 1/2 → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), lossK u c K (cutB u K c ξ ε) / ε ≤
        (1+2*ξ)*outsideGain u c K + η) : slopeB (rate u) c := by
  intro r hr
  let G := outsideGain u c K
  let η := -r*c/8
  have cp : 0 < c := by linarith
  have ep : 0 < η := by unfold η;exact div_pos (mul_pos (neg_pos.mpr hr) cp) (by norm_num)
  have small : ∀ᶠ x in 𝓝[>] (0:ℝ), 2*x*G < η := by
    have h : Continuous (fun x : ℝ => 2*x*G) := by fun_prop
    exact (h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using ep)))
  obtain ⟨ξ,l,p,t⟩ := (small.and ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))).exists
  apply Eventually.frequently
  filter_upwards [thm5 ξ p t η ep,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ep),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos cp))] with ε h e a b
  have pe : 0 < ε := e
  have pc : 0 < c-ε := by linarith
  have d := dropEstimate hu ha hp hc hk pe (cutAllowed hu.continuous hp hk ξ ε) (cutSub ξ ε)
  rw [opt] at d
  have loss := (div_le_iff₀ pe).mp h
  have le : r*(c-ε) + 2*ξ*G + η + ε < 0 := by
    unfold η at *
    nlinarith
  unfold rate
  rw [lt_div_iff₀ pe,lt_sub_iff_add_lt,lt_div_iff₀ pc]
  have eq : (1-ε/c)*bestH u c = bestH u c/c*(c-ε) := by field_simp
  rw [eq] at d
  unfold G at le
  linarith [mul_neg_of_pos_of_neg pe le]
#print axioms farSecond
#print axioms nearSecond
#print axioms sharpSlope

