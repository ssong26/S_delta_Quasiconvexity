import ICap
import IRotate
import FLive
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}

theorem fiberFubini (e : Facing) (ε : ℝ) {W : Set Plane} (m : MeasurableSet W)
    {g : Plane → ℝ} (ig : IntegrableOn g W volume) :
    Integrable (fun z => fiberCost e z W g ε) volume ∧
    (∫ z, fiberCost e z W g ε) = (∫ p in W, g p) / ε := by
  let f := W.indicator g
  have h := ((rotatedMP e).integrable_comp_emb (rotated e).measurableEmbedding).mpr
    ((integrable_indicator_iff m).mpr ig)
  have j (z) : fiberCost e z W g ε = (∫ r, (f ∘ rotated e) (z,r)) / ε := by
    have b : MeasurableSet (fiber e z W) :=
      m.preimage (show Continuous (fromLine e z) by unfold fromLine pair;fun_prop).measurable
    rw [fiberCost,← integral_indicator b]
    congr 1
  simp_rw [j]
  refine ⟨h.integral_prod_left.div_const ε,?_⟩
  rw [integral_div,← integral_prod _ h,← integral_indicator m]
  exact congrArg (fun t : ℝ => t/ε) ((rotatedMP e).integral_comp' f)

theorem capBill (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (j : Patch) :
    Integrable (cap u K c β j) volume ∧ (∫ z, cap u K c β j z) = bill u K c β j := by
  let G := footGraph u K c β j
  let P := footPoint j.1 G
  let T := live K j.1 ∩ unitTile
  let f := T.indicator (costSlice u K c β j)
  have mt : MeasurableSet T := (liveMeas hk.1 _).inter tileIsMeas
  have h := footCompact hs ha hp hc hk.1 hb j
  have m := (h.image continuous_fst).measurableSet
  have gc : Continuous (fun x => -Gc c (jacobian u x)) :=
    (gcC.comp (continuous_const.prodMk (jacSmooth hs))).neg
  have ig : Integrable (costSlice u K c β j) (sliceMeasure u K c β j) :=
    sliceIntegrable hs ha hp hc hk hb j gc
  have i : Integrable f (sliceMeasure u K c β j) := ig.indicator mt
  have w : Integrable (f ∘ P) (volume.restrict (Prod.fst '' G)) :=
    (integrable_map_measure i.aestronglyMeasurable (footMeas h).aemeasurable).mp i
  refine ⟨(integrable_indicator_iff m).mpr w,?_⟩
  change (∫ z, (Prod.fst '' G).indicator (f ∘ P) z) = _
  rw [integral_indicator m,bill,liveMeasure,projected,Measure.restrict_restrict (liveMeas hk.1 _),
    ← integral_indicator mt]
  exact (integral_map (footMeas h).aemeasurable i.aestronglyMeasurable).symm

theorem capNN (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (j : Patch) (z : ℝ) :
    0 ≤ cap u K c β j z := by
  unfold cap
  dsimp only
  by_cases h : z ∈ Prod.fst '' footGraph u K c β j
  · rw [indicator_of_mem h]
    rw [Set.indicator]
    split_ifs
    case neg => exact le_rfl
    obtain ⟨⟨⟨p,q⟩,m,a⟩,_,_⟩ := footOn (footCompact hs ha hp hc hk.1 hb j) h
    rw [← a]
    exact mul_nonneg ((div_nonneg dist_nonneg ((half_pos hb).trans_le (sliceLower hc hb m)).le).trans
      (sliceMax hs ha hp hc hk hb m).1) (lossBound _ _ (by linarith [m.1.2.2.2.1])).1
  rw [indicator_of_notMem h]

theorem reverseBound {F : ℝ → ℝ → ℝ} {B D : ℝ → ℝ}
    (ib : Integrable B volume) (bd : ∀ x, 0 ≤ B x) (id : Integrable D volume)
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (F ε) volume ∧ ∀ x, ‖F ε x‖ ≤ D x)
    (l : ∀ x r, B x < r → ∀ᶠ ε in 𝓝[>] (0:ℝ), F ε x ≤ r)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (∫ x, F ε x) ≤ (∫ x, B x) + t := by
  let E := fun ε x => max (F ε x - B x) 0
  have ie (ε) (a : Integrable (F ε) volume) : Integrable (E ε) volume :=
    (a.sub ib).pos_part
  have z : Tendsto (fun ε => ∫ x, E ε x) (𝓝[>] 0) (𝓝 0) := by
    have lim : Tendsto (fun ε => ∫ x, E ε x) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (F := E) D ?_ ?_ id ?_
      · exact h.mono fun ε m => (ie ε m.1).aestronglyMeasurable
      · filter_upwards [h] with ε m
        exact Eventually.of_forall fun x => by
          have a := m.2 x
          rw [Real.norm_eq_abs] at a
          rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [(le_abs_self _).trans a,bd x]) ((abs_nonneg _).trans a)
      · apply Eventually.of_forall
        intro x
        apply Metric.tendsto_nhds.mpr
        intro r hr
        filter_upwards [l x (B x+r/2) (by linarith)] with ε m
        rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
        exact max_lt (by linarith) hr
  
    simpa using lim
  filter_upwards [h,z.eventually (gt_mem_nhds ht)] with ε m a
  refine (integral_mono m.1 (ib.add (ie ε m.1)) (fun x => ?_)).trans ?_
  · change F ε x ≤ B x + max (F ε x - B x) 0
    linarith [le_max_left (F ε x - B x) 0]
  rw [integral_add' ib (ie ε m.1)]
  exact add_le_add le_rfl a.le
#print axioms fiberFubini
#print axioms capBill
#print axioms capNN
#print axioms reverseBound

