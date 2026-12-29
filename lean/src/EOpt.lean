import E13
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey
open scoped Classical
def score (u : Plane → Plane) (c : ℝ) (K : Set Plane) :=
  ∫ x in Kᶜ, Gc c (jacobian u x) ∂μ
def scores (u : Plane → Plane) (c : ℝ) := score u c '' {K | allowed u c K}
def bestH (u : Plane → Plane) (c : ℝ) := sSup (scores u c)
def rate (u : Plane → Plane) (c : ℝ) := bestH u c / c
variable {u : Plane → Plane} {k : NNReal} {A : Mat} {c : ℝ}
theorem onK (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) {K} (hk : allowed u c K) :
    ∀ᵐ x ∂μ, x ∈ K → X (jacobian u x) ≤ c := by
  have e := Real.coe_toNNReal c (by linarith)
  have h : 1 < c.toNNReal := by rw [← NNReal.coe_lt_coe,e,NNReal.coe_one];exact hc
  obtain ⟨v,hv,eq,_⟩ := periodicExtension A ha _ h K hk.2.1 u hp hk.2.2
  filter_upwards [jacAgree hu hv] with x hx
  intro hx'
  rw [← hx (eq hx')]
  exact (jacBound hv x).trans_eq e

def payoff (u : Plane → Plane) (c : ℝ) (K : Set Plane) :=
  Kᶜ.indicator (fun x => Gc c (jacobian u x))
theorem payI (hu : LipschitzWith k u) {K} (hk : allowed u c K) :
    Integrable (payoff u c K) μ := (gcInt c hu).indicator hk.1.measurableSet.compl
theorem payEq {K} (hk : allowed u c K) :
    (∫ x, payoff u c K x ∂μ) = score u c K := integral_indicator hk.1.measurableSet.compl
theorem gcC : Continuous (fun z : ℝ × Mat => Gc z.1 z.2) := by
  simp only [gcEq,cost]
  have := Xc.comp (continuous_snd (X := ℝ) (Y := Mat))
  have := Yc.comp (continuous_snd (X := ℝ) (Y := Mat))
  exact ((Xc.comp continuous_snd).sub continuous_fst).mul ((Yc.comp continuous_snd).add continuous_fst)
set_option maxHeartbeats 350000
theorem payBound (hu : LipschitzWith k u) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 c)) :
    ∃ C : ℝ, ∀ r ∈ insert c (range b), ∀ K x, ‖payoff u r K x‖ ≤ C := by
  let F := fun z : ℝ × Op => Gc z.1 (jet 0 z.2)
  have cf : Continuous F := by
    unfold F
    simp only [gcEq,cost]
    have j : Continuous (fun z : ℝ × Op => jet 0 z.2) := (jetC 0).comp continuous_snd
    exact ((Xc.comp j).sub continuous_fst).mul ((Yc.comp j).add continuous_fst)
  obtain ⟨C,hC⟩ := (hb.isCompact_insert_range.prod (isCompact_closedBall (0 : Op) (k:ℝ))).exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max 0 C,fun r hr K x => ?_⟩
  have h := hC (r,fderiv ℝ u x) ⟨hr,
    Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact norm_fderiv_le_of_lipschitz ℝ hu)⟩
  unfold payoff
  rw [indicator_apply]
  split
  · apply le_max_of_le_right
    simpa only [F,jet,zero_add,jacobian] using h
  · rw [norm_zero];exact le_max_left _ _

theorem scoreBound (hu : LipschitzWith k u) (c : ℝ) : BddAbove (scores u c) := by
  obtain ⟨C,hC⟩ := payBound hu (b := fun _ => c) tendsto_const_nhds
  refine ⟨∫ _ : Plane, C ∂μ, ?_⟩
  rintro _ ⟨K,hK,rfl⟩
  rw [← payEq hK]
  exact integral_mono (payI hu hK) (integrable_const _) fun x =>
    (le_abs_self _).trans (hC c (mem_insert _ _) K x)

theorem scoreLimit (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) {b t : ℕ → ℝ} {a : ℝ} (hb : Tendsto b atTop (𝓝 c))
    (ht : Tendsto t atTop (𝓝 a)) (K : ℕ → Set Plane) (hk : ∀ n, allowed u (b n) (K n))
    (hle : ∀ n, t n ≤ score u (b n) (K n)) :
    ∃ S, allowed u c S ∧ a ≤ score u c S := by
  obtain ⟨S,hs,σ,hσ,out⟩ := compactAllowed hu.continuous hb K hk
  let g := payoff u c S
  let w := fun n => payoff u (b (σ n)) (K (σ n))
  let F := fun n x => max (g x) (w n x)
  have ig : Integrable g μ := payI hu hs
  have iw (n) : Integrable (w n) μ := payI hu (hk _)
  have iF (n) : Integrable (F n) μ := ig.sup (iw n)
  obtain ⟨C,hC⟩ := payBound hu hb
  refine ⟨S,hs,?_⟩
  rw [← payEq hs]
  apply le_of_tendsto_of_tendsto (ht.comp hσ.tendsto_atTop)
    (show Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) from ?_)
  · filter_upwards with n
    exact (hle (σ n)).trans ((payEq (hk _)).ge.trans
      (integral_mono (iw n) (iF n) fun x => le_max_right _ _))
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · exact fun n => (iF n).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with x
    unfold F
    rcases le_total (g x) (w n x) with l|l
    · rw [max_eq_right l]; exact hC (b (σ n)) (Or.inr (mem_range_self (σ n))) (K (σ n)) x
    · rw [max_eq_left l]; exact hC c (Or.inl rfl) S x
  filter_upwards [onK hu ha hp hc hs] with x hx
  let J := jacobian u x
  have lim : Tendsto (fun n => Gc (b (σ n)) J) atTop (𝓝 (Gc c J)) :=
    by
      simp only [gcEq,cost]
      have l := hb.comp hσ.tendsto_atTop
      exact (tendsto_const_nhds.sub l).mul (tendsto_const_nhds.add l)
  by_cases h : x ∈ S
  · have neg : Gc c J ≤ 0 := by
      rw [gcEq,cost]
      have l : X J ≤ c := hx h
      apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l)
      unfold X at l
      unfold Y
      linarith [(nn J).1]
    have z : g x = 0 := indicator_of_notMem (notMem_compl_iff.mpr h) _
    have up := (tendsto_const_nhds (x := (0:ℝ))).max lim
    rw [max_eq_left neg,← z] at up
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (fun n => le_max_left _ _)
    intro n
    change max (g x) (w n x) ≤ max (g x) (Gc (b (σ n)) J)
    unfold w payoff
    rw [indicator_apply]
    split
    · exact le_rfl
    · rw [z,max_self]; exact le_max_left _ _
  · have z : g x = Gc c J := indicator_of_mem (mem_compl h) _
    have l := (tendsto_const_nhds (x := g x)).max lim
    rw [← z,max_self] at l
    apply l.congr'
    filter_upwards [out x h] with n hn
    exact congrArg (max (g x)) (indicator_of_mem (mem_compl hn) (fun y => Gc (b (σ n)) (jacobian u y))).symm

theorem attainH (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) : ∃ K, allowed u c K ∧ score u c K = bestH u c := by
  have ne : (scores u c).Nonempty :=
    ⟨_,∅,⟨isClosed_empty,by simp [PerSet],LipschitzOnWith.of_dist_le_mul (by simp)⟩,rfl⟩
  obtain ⟨t,_,ht,h⟩ := exists_seq_tendsto_sSup ne (scoreBound hu c)
  choose K hk he using (show ∀ n, ∃ K, allowed u c K ∧ score u c K = t n from h)
  obtain ⟨S,hs,l⟩ := scoreLimit hu ha hp hc (b := fun _ => c) tendsto_const_nhds ht K hk
    (fun n => (he n).ge)
  exact ⟨S,hs,le_antisymm (le_csSup (scoreBound hu c) ⟨_,hs,rfl⟩) l⟩

theorem upperH (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) : rightUpper (rate u) c := by
  intro r hr
  by_contra bad
  obtain ⟨b,hb,hh⟩ := exists_seq_forall_of_frequently
    ((show ∃ᶠ y in 𝓝[>] c, ¬ rate u y < r from not_eventually.mp bad).and_eventually (show ∀ᶠ y in 𝓝[>] c, c < y from self_mem_nhdsWithin))
  have h1 (n) : 1 < b n := hc.trans (hh n).2
  have hb' := hb.mono_right nhdsWithin_le_nhds
  choose K hk he using fun n => attainH hu ha hp (h1 n)
  obtain ⟨S,hs,l⟩ := scoreLimit hu ha hp hc hb' (hb'.const_mul r) K hk (by
    intro n
    rw [he]
    exact (le_div_iff₀ (show 0 < b n by linarith [h1 n])).mp (le_of_not_gt (hh n).1))
  exact (not_lt.mpr (l.trans (le_csSup (scoreBound hu c) ⟨_,hs,rfl⟩)))
    ((div_lt_iff₀ (show 0 < c by linarith)).mp hr)

#print axioms onK
#print axioms payI
#print axioms payEq
#print axioms gcC
#print axioms payBound
#print axioms scoreBound
#print axioms scoreLimit
#print axioms attainH
#print axioms upperH


