import MEndC
import HEdge
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
def allBase : Measure EndIndex := Measure.count.prod ((volume : Measure ℝ).prod Measure.count)
theorem baseInt {F : EndIndex → ℝ≥0∞} (m : Measurable F) :
    ∫⁻ z, F z ∂allBase = ∑' i, ∑' j, ∫⁻ w, F (i,w,j) := by
  unfold allBase
  rw [lintegral_prod _ m.aemeasurable,lintegral_count]
  congr 1;funext i
  rw [lintegral_prod (fun y : ℝ × Bool => F (i,y)) (m.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  simp only [lintegral_count]
  rw [lintegral_tsum]
  intro j
  exact (m.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aemeasurable
theorem baseSlice {Q : EndIndex → Prop} (h : ∀ᵐ z ∂allBase, Q z) (i : ℕ) (j : Bool) :
    ∀ᵐ w : ℝ, Q (i,w,j) := by
  obtain ⟨N,s,mN,z⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [← lintegral_indicator_one mN,baseInt (measurable_one.indicator mN)] at z
  have a := ENNReal.tsum_eq_zero.mp (ENNReal.tsum_eq_zero.mp z i) j
  have mm : Measurable (fun w : ℝ => ((i,w,j):EndIndex)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  replace a := (lintegral_eq_zero_iff ((measurable_one.indicator mN).comp mm)).mp a
  filter_upwards [a] with w hw
  by_contra n
  have : ((i,w,j):EndIndex) ∈ N := s n
  simp [indicator_of_mem this] at hw
theorem baseAe {Q : EndIndex → Prop} (h : ∀ i j, ∀ᵐ w : ℝ, Q (i,w,j)) : ∀ᵐ z ∂allBase, Q z := by
  choose N s mN z using fun i j => exists_measurable_superset_of_null (ae_iff.mp (h i j))
  let M : Set EndIndex := {z | z.2.1 ∈ N z.1 z.2.2}
  have mM : MeasurableSet M := by
    have : M = ⋃ i, ⋃ j, {z : EndIndex | z.1 = i ∧ z.2.2 = j ∧ z.2.1 ∈ N i j} := by
      ext z;simp [M]
    rw [this]
    refine .iUnion fun i => .iUnion fun j => ?_
    exact (measurable_fst (measurableSet_singleton i)).inter
      ((measurable_snd.snd (measurableSet_singleton j)).inter (measurable_snd.fst (mN i j)))
  refine measure_mono_null (t := M) (fun x hx => s x.1 x.2.2 hx) ?_
  rw [← lintegral_indicator_one mM,baseInt (measurable_one.indicator mM)]
  refine ENNReal.tsum_eq_zero.mpr fun i => ENNReal.tsum_eq_zero.mpr fun j => ?_
  have : (fun w => M.indicator (1 : EndIndex → ℝ≥0∞) (i,w,j)) = (N i j).indicator 1 := by
    funext w;simp only [indicator,M,mem_ofPred_eq];rfl
  rw [this,lintegral_indicator_one (mN i j),z]

variable {u v : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}
theorem baseEq : lineBase u K c = allBase.restrict (activeEnds (lineS u K c)) := rfl

theorem tileDist (z : EndIndex) : dist (tilePair u K c z).1 (tilePair u K c z).2 =
    dist (endsAt u K c z.1 z.2.1).1 (endsAt u K c z.1 z.2.1).2 := by
  obtain ⟨i,w,j⟩ := z
  cases j <;> simp only [tilePair,endPair,dist_eq_norm,sub_sub_cancel,Bool.false_eq_true,if_false,if_true,Prod.fst_swap,Prod.snd_swap]
  exact norm_sub_rev _ _

/-- a measurable version of the edge density -/
theorem edgeVersion (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K)
    (ms : ∀ i, MeasurableSet (lineS u K c i)) :
    ∃ G : EndIndex → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧ ∀ᵐ z ∂allBase, z ∈ activeEnds (lineS u K c) →
      0 ≤ edgeM u v K c z → G z = edgeM u v K c z := by
  choose h mh eh using fun i j => edgeMeasurable hu hp hk hv hc eq i j
  have mt := tileMeas hu hk.1 c
  refine ⟨fun z => (h z.1 z.2.2 z.2.1).toReal/dist (tilePair u K c z).1 (tilePair u K c z).2,?_,?_,?_⟩
  · refine Measurable.div ?_ (mt.fst.dist mt.snd)
    apply measurable_from_prod_countable_right
    intro i
    apply measurable_from_prod_countable_left
    intro j
    exact (mh i j).ennreal_toReal
  · intro z;exact div_nonneg ENNReal.toReal_nonneg dist_nonneg
  · apply baseAe
    intro i j
    have := (ae_restrict_iff' (ms i)).mp (eh i j)
    filter_upwards [this] with w q m e
    have o := (pairOuter hk hp m).2.2.1
    have p := dist_pos.mpr o
    rw [← q m,tileDist,ENNReal.toReal_ofReal (mul_nonneg dist_nonneg e)]
    rw [tileDist] at p
    field_simp
#print axioms edgeVersion
