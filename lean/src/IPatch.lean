import IInt
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}

theorem windowI (hs : ContDiff ℝ 1 u) (c β ξ L ε : ℝ) (j : Patch) (K : Set Plane) :
    IntegrableOn (fun p => -Gc c (jacobian u p)) (window u K c β ξ L ε j) volume := by
  have gc : Continuous (fun p => -Gc c (jacobian u p)) :=
    (gcC.comp (continuous_const.prodMk (jacSmooth hs))).neg
  have k := compactCell.image (show Continuous (fun x : Plane => x-offset L ε) by fun_prop)
  apply (gc.continuousOn.integrableOn_compact k).mono_set
  intro x h
  exact ⟨x+offset L ε,h.2.1,add_sub_cancel_right _ _⟩

theorem windowWidth {e : Facing} {R C ε z : ℝ} {W : Set Plane}
    (he : 0 < ε) (hC : 0 < C) (m : W ⊆ K)
    (diam : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ R)
    (gap : ∀ x ∈ W, ∀ t : ℝ, C*ε ≤ t → t ≤ R → x-t • (e.1 : Plane) ∉ K)
    {r s : ℝ} (a : r ∈ fiber e z W) (b : s ∈ fiber e z W) : r-s < C*ε := by
  by_contra! h
  have d : r-s ≤ R := (le_abs_self _).trans ((lineDist e z r s).ge.trans (diam _ a _ b))
  apply gap _ a _ h d
  rw [lineMove e z r s,add_sub_cancel_right]
  exact m b

set_option maxHeartbeats 1400000 in
theorem patchBound (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (hξ : 0 < ξ) (hξ' : ξ < 1/2)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    {R C : ℝ} (hr : 0 < R) (hC : 0 < C) {j : Patch}
    (small : ∀ x ∈ (j.2 : Set Plane), ∀ y ∈ (j.2 : Set Plane), dist x y ≤ R/2)
    (base : ∀ (e : Facing) (p : Plane), p ∈ Prod.fst '' arcPairs u K c β e →
      ∀ t : ℝ, 0 < t → t ≤ R → p-t • (e.1 : Plane) ∉ K)
    (gap : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (e : Facing) (x : Plane), x ∈ arcRelease u K c β ξ ε e →
      ∀ t : ℝ, C*ε ≤ t → t ≤ R → x-t • (e.1 : Plane) ∉ K)

    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∫ p in window u K c β ξ (C+1) ε j, -Gc c (jacobian u p)) / ε ≤
        (1/2+ξ)*bill u K c β j + t := by
  let W := fun ε => window u K c β ξ (C+1) ε j
  let g := fun p => -Gc c (jacobian u p)
  let F := fun ε z => fiberCost j.1 z (W ε) g ε
  have gc : Continuous g := (gcC.comp (continuous_const.prodMk (jacSmooth hs))).neg
  have mw (ε) := windowMeas hs hk.1 c β ξ (C+1) ε j
  have data (ε) := fiberFubini j.1 ε (mw ε) (windowI hs c β ξ (C+1) ε j K)
  let T := (fun p : Plane × Plane => p.1-p.2) '' (cell ×ˢ closedBall (0:Plane) 1)
  have k : IsCompact T := (compactCell.prod (isCompact_closedBall _ _)).image (by fun_prop)
  obtain ⟨M,b⟩ := k.exists_bound_of_continuousOn gc.continuousOn
  let V := crossCoord j.1 '' T
  have v : IsCompact V := k.image (by unfold crossCoord;fun_prop)
  let D := V.indicator (fun _ => |M| *(2*C))
  have ig : Integrable D volume := (integrable_indicator_iff v.measurableSet).mpr
    (integrableOn_const v.measure_lt_top.ne)
  have dom : ∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (F ε) volume ∧ ∀ z, ‖F ε z‖ ≤ D z := by
    filter_upwards [gap,self_mem_nhdsWithin,(offsetZero (C+1)).eventually
      (closedBall_mem_nhds _ one_pos)] with ε h ep o
    have he : 0 < ε := ep
    have sub (x) (a : x ∈ W ε) : x ∈ T :=
      ⟨(x+offset (C+1) ε,offset (C+1) ε),⟨a.2.1,o⟩,add_sub_cancel_right _ _⟩
    have diam (x) (a : x ∈ W ε) (y) (d : y ∈ W ε) : dist x y ≤ R := by
      have l := small _ a.2.2 _ d.2.2
      rw [dist_add_right] at l
      linarith
    refine ⟨(data ε).1,?_⟩
    intro z
    rcases (fiber j.1 z (W ε)).eq_empty_or_nonempty with emp|⟨s,a⟩
    · have q : 0 ≤ D z := by unfold D;rw [indicator];split <;> positivity
      simpa [F,fiberCost,emp] using q
    have vz : z ∈ V := ⟨_,sub _ a,crossFrom _ _ _⟩
    have w {r s : ℝ} (a : r ∈ fiber j.1 z (W ε)) (d : s ∈ fiber j.1 z (W ε)) :=
      windowWidth he hC (show W ε ⊆ K from fun _ x => x.1.1) diam
        (fun _ x => h j.1 _ x.1) a d
    unfold D
    rw [indicator_of_mem vz]
    refine (fiberBound (g := g) (z := z) (e := j.1) he (abs_nonneg M) (mw ε)
      (show s-C*ε ≤ s+C*ε by linarith [mul_pos hC he]) ?_).trans_eq ?_
    · intro r l
      exact ⟨⟨by linarith [w a l],by linarith [w l a]⟩,(b _ (sub _ l)).trans (le_abs_self _)⟩
    · field_simp
      <;> ring
  obtain ⟨ic,cost⟩ := capBill hs ha hp hc hk hb j
  have d := reverseBound (ic.const_mul (1/2+ξ))
    (fun z => mul_nonneg (by linarith) (capNN hs ha hp hc hk hb j z)) ig dom
    (capAt hs ha hp hc hk hb hξ hξ' reg hr hC small base gap) ht
  filter_upwards [d] with ε m
  rw [integral_const_mul,cost] at m
  exact (data ε).2.ge.trans m
#print axioms windowI
#print axioms windowWidth
#print axioms patchBound

