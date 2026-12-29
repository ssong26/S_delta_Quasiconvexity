import ILimit
import ILocal
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}
def fiber (e : Facing) (z : ℝ) (W : Set Plane) := fromLine e z ⁻¹' W
def fiberCost (e : Facing) (z : ℝ) (W : Set Plane) (g : Plane → ℝ) (ε : ℝ) :=
  (∫ r in fiber e z W, g (fromLine e z r)) / ε
def cap (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (j : Patch) :=
  let G := footGraph u K c β j
  let p := footPoint j.1 G
  (Prod.fst '' G).indicator (fun z =>
    (live K j.1 ∩ unitTile).indicator (costSlice u K c β j) (p z))

theorem fiberBound {e : Facing} {z : ℝ} {W : Set Plane} {g : Plane → ℝ}
    {ε M a b : ℝ} (he : 0 < ε) (hm : 0 ≤ M) (m : MeasurableSet W)
    (ab : a ≤ b) (s : ∀ r ∈ fiber e z W, r ∈ Icc a b ∧ ‖g (fromLine e z r)‖ ≤ M) :
    ‖fiberCost e z W g ε‖ ≤ M * (b-a) / ε := by
  have h : MeasurableSet (fiber e z W) :=
    m.preimage (show Continuous (fromLine e z) by unfold fromLine pair;fun_prop).measurable
  have l : fiber e z W ⊆ Icc a b := fun r k => (s r k).1
  have q := measureReal_mono (μ := volume) l (isCompact_Icc.measure_lt_top.ne)
  rw [Real.volume_real_Icc_of_le ab] at q
  haveI : IsFiniteMeasure (volume.restrict (fiber e z W)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact (measure_mono l).trans_lt isCompact_Icc.measure_lt_top⟩
  have w := norm_integral_le_of_norm_le_const (μ := volume.restrict (fiber e z W)) (f := fun r => g (fromLine e z r))
    (ae_restrict_of_forall_mem h fun r k => (s r k).2)
  rw [Measure.real,Measure.restrict_apply_univ] at w
  rw [fiberCost,norm_div,Real.norm_eq_abs ε,abs_of_pos he]
  exact div_le_div_of_nonneg_right (w.trans (mul_le_mul_of_nonneg_left q hm)) he.le

theorem capAt (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (hξ : 0 < ξ) (hξ' : ξ < 1/2)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    {R C : ℝ} (hr : 0 < R) (hC : 0 < C) {j : Patch}
    (small : ∀ x ∈ (j.2 : Set Plane), ∀ y ∈ (j.2 : Set Plane), dist x y ≤ R/2)
    (base : ∀ (e : Facing) (p : Plane), p ∈ Prod.fst '' arcPairs u K c β e →
      ∀ t : ℝ, 0 < t → t ≤ R → p-t • (e.1 : Plane) ∉ K)
    (gap : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (e : Facing) (x : Plane), x ∈ arcRelease u K c β ξ ε e →
      ∀ t : ℝ, C*ε ≤ t → t ≤ R → x-t • (e.1 : Plane) ∉ K)
    (z B : ℝ) (budget : (1/2+ξ)*cap u K c β j z < B) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      fiberCost j.1 z (window u K c β ξ (C+1) ε j) (fun p => -Gc c (jacobian u p)) ε ≤ B := by
  let G := footGraph u K c β j
  let W := fun ε => window u K c β ξ (C+1) ε j
  let g := fun p => -Gc c (jacobian u p)
  have gc : Continuous g := (gcC.comp (continuous_const.prodMk (jacSmooth hs))).neg
  by_cases m : z ∈ Prod.fst '' G
  case neg =>
    have zero : cap u K c β j z = 0 := by unfold cap;dsimp only;rw [indicator_of_notMem m]
    rw [zero,mul_zero] at budget
    filter_upwards [noFoot hs ha hp hc hk hb hξ' (C+1) j m] with ε h
    have f : fiber j.1 z (W ε) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun r k => h _ k (crossFrom j.1 z r)
    change fiberCost j.1 z (W ε) g ε ≤ B
    simpa [fiberCost,f] using budget.le
  let p := footPoint j.1 G z
  let a := -Real.log (peak G z)
  obtain ⟨hit,pj,_⟩ := footOn (footCompact hs ha hp hc hk.1 hb j) m
  have lc := localWindow hr hC small base gap hit pj
  have step (r) : fromLine j.1 z r = p+(r-a) • (j.1.1 : Plane) := lineMove _ _ _ _
  have sub : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r ∈ fiber j.1 z (W ε),
      0 ≤ r-a ∧ r-a < C*ε ∧ p ∈ unitTile := by
    filter_upwards [lc] with ε k
    intro r h
    exact k _ (by rw [← step];exact h)
  have ce : cap u K c β j z = (live K j.1 ∩ unitTile).indicator (costSlice u K c β j) p :=
    by unfold cap;dsimp only;rw [indicator_of_mem m]
  by_cases active : p ∈ live K j.1 ∩ unitTile
  case neg =>
    rw [ce,indicator_of_notMem active,mul_zero] at budget
    have kill : ∃ δ > (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ δ → p+t • (j.1.1 : Plane) ∈ K → p ∈ unitTile → False := by
      by_contra! k
      have w := k 1 one_pos
      obtain ⟨t,_,_,_,u₀⟩ := w
      exact active ⟨fun δ d => by obtain ⟨s,b,c,f,_⟩ := k δ d;exact ⟨s,b,c,f⟩,u₀.1⟩
    obtain ⟨δ,d,k⟩ := kill
    have tc : Tendsto (fun ε : ℝ => C*ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul C)
    filter_upwards [sub,tc.eventually (gt_mem_nhds d)] with ε h l
    have tiny : fiber j.1 z (W ε) ⊆ {a} := by
      intro r v
      obtain ⟨x,y,w⟩ := h r v
      rcases x.eq_or_lt with f|f
      · exact show r = a by linarith
      · apply (k _ f (y.trans l).le _ w).elim
        rw [← step]
        exact v.1.1
    have null := measure_mono_null tiny (measure_singleton (μ := volume) a)
    change fiberCost j.1 z (W ε) g ε ≤ B
    rw [fiberCost,setIntegral_measure_zero _ null,zero_div]
    exact budget.le
  rw [ce,indicator_of_mem active] at budget
  obtain ⟨⟨x,q⟩,hit₀,px⟩ := hit
  change x = p at px
  subst x
  have mp : p ∈ K := hit₀.1.2.1
  have gn : 0 ≤ g p := (lossBound _ _ (reg p mp)).1
  have wn := (div_nonneg dist_nonneg ((half_pos hb).trans_le (sliceLower hc hb hit₀)).le).trans
    (sliceMax hs ha hp hc hk hb hit₀).1
  let U := (1/2+ξ)*sliceW u K c β j.1 p
  have un : 0 ≤ U := mul_nonneg (by linarith) wn
  have bud : U*g p < B := by unfold U;rw [mul_assoc];exact budget
  have cont : Continuous (fun t : ℝ => (U+t)*(g p+t)) := by fun_prop
  obtain ⟨t,t₀,t₁⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (cont.continuousWithinAt.eventually (gt_mem_nhds
      (show (U+0)*(g p+0) < B by simpa using bud)))).exists
  let M := g p+t
  let D := U+t
  have bM : g p < M := lt_add_of_pos_right _ t₀
  have bD : U < D := lt_add_of_pos_right _ t₀
  have mD : D*M < B := t₁
  have dp := un.trans_lt bD
  have sharp := sharpGlobal hs ha hp hc hk hb hξ hξ' hit₀.1.1 mp j.1 hC dp bD
  obtain ⟨δ,hδ,f⟩ := Metric.mem_nhds_iff.mp (gc.continuousAt.preimage_mem_nhds (gt_mem_nhds bM))
  filter_upwards [sharp,sub,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hδ hC))] with ε k v ep le
  have he : 0 < ε := ep
  have w : ∀ r ∈ fiber j.1 z (W ε), r ∈ Icc a (a+D*ε) ∧ ‖g (fromLine j.1 z r)‖ ≤ M := by
    intro r t
    obtain ⟨s₀,s₁,_⟩ := v r t
    obtain ⟨h₀,h₁,y,my,n,arc,l⟩ := t.1
    have e := k (r-a) s₀ s₁.le
    rw [← step] at e
    have sl := e h₁ y my n arc l
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g (fromLine j.1 z r) from (lossBound _ _ (reg _ h₀)).1)]
    apply le_of_lt
    apply f
    rw [mem_ball,show p = fromLine j.1 z a from rfl,lineDist,abs_of_nonneg s₀]
    exact s₁.trans (by linarith [(lt_div_iff₀ hC).mp le])
  have l := fiberBound he (gn.trans bM.le) (windowMeas hs hk.1 c β ξ (C+1) ε j)
    (le_add_of_nonneg_right (mul_pos dp he).le) w
  refine (le_abs_self _).trans (l.trans ?_)
  rw [add_sub_cancel_left,← mul_assoc,mul_div_cancel_right₀ _ he.ne',mul_comm]
  exact mD.le
#print axioms fiberBound
#print axioms capAt



