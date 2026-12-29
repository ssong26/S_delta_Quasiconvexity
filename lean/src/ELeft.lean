import EMargin
import ETrim
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey
open scoped Classical
variable {u : Plane → Plane} {k : NNReal} {A : Mat} {c : ℝ}
theorem trimLimit (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) {K} (hk : allowed u c K) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n => score u (b n) (trimK u K (b n))) atTop (𝓝 (score u c K)) := by
  have h (n) := trimAllowed hu.continuous hp hk.1 hk.2.1 (b n)
  simp_rw [← payEq hk,← payEq (h _)]
  obtain ⟨C,hC⟩ := payBound hu hb
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · exact fun n => (payI hu (h n)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun x => hC (b n) (Or.inr (mem_range_self n)) _ x
  have h1 : 1 < c.toNNReal := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (by linarith),NNReal.coe_one];exact hc
  obtain ⟨v,hv,eq,per⟩ := periodicExtension A ha _ h1 K hk.2.1 u hp hk.2.2
  filter_upwards [jacAgree hu hv,onK hu ha hp hc hk,
    ae_restrict_of_ae (hv.ae_differentiableAt (μ := volume))] with x he hx hd
  have lim : Tendsto (fun n => Gc (b n) (jacobian u x)) atTop (𝓝 (Gc c (jacobian u x))) := by
    simp only [gcEq,cost]
    exact (tendsto_const_nhds.sub hb).mul (tendsto_const_nhds.add hb)
  by_cases m : x ∈ K
  · rw [show payoff u c K x = 0 from indicator_of_notMem (notMem_compl_iff.mpr m) _]
    rcases (hx m).eq_or_lt with e|l
    · have z : Gc c (jacobian u x) = 0 := by rw [gcEq,cost,e,sub_self,zero_mul]
      rw [z] at lim
      apply squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp lim)
      exact norm_indicator_le_norm_self _ _
    · rw [← he (eq m)] at l
      obtain ⟨a,ac,bound⟩ := strictMargin hv ha per hc hd l
      apply tendsto_const_nhds.congr'
      filter_upwards [hb.eventually (lt_mem_nhds ac)] with n hn
      have mem : x ∈ trimK u K (b n) := by
        refine ⟨m,fun q hq => ?_⟩
        rw [← eq m,← eq hq]
        exact (bound q).trans (mul_le_mul_of_nonneg_right hn.le dist_nonneg)
      exact (indicator_of_notMem (notMem_compl_iff.mpr mem) _).symm
  · rw [show payoff u c K x = Gc c (jacobian u x) from indicator_of_mem (mem_compl m) _]
    apply lim.congr'
    filter_upwards with n
    have hn : x ∉ trimK u K (b n) := fun h => m h.1
    exact (indicator_of_mem (mem_compl hn) (fun y => Gc (b n) (jacobian u y))).symm

theorem lowerH (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) : leftLower (rate u) c := by
  intro r hr
  by_contra bad
  obtain ⟨b,hb,hh⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ y in 𝓝[<] c, ¬ r < rate u y from not_eventually.mp bad)
  have h := hb.mono_right nhdsWithin_le_nhds
  obtain ⟨K,hk,e⟩ := attainH hu ha hp hc
  have lim := trimLimit hu ha hp hc hk h
  rw [e] at lim
  apply (not_le.mpr hr)
  unfold rate
  apply le_of_tendsto (lim.div h (by linarith))
  filter_upwards [h.eventually (lt_mem_nhds (show 0 < c by linarith))] with n hn
  have l := trimAllowed hu.continuous hp hk.1 hk.2.1 (b n)
  exact (div_le_div_of_nonneg_right (le_csSup (scoreBound hu (b n)) ⟨_,l,rfl⟩) hn.le).trans
    (le_of_not_gt (hh n))
#print axioms trimLimit
#print axioms lowerH
