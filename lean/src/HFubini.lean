import HPoint
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}
theorem massSummable (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) :
    (∀ i, IntegrableOn (areaMass u v K c i) (fullStrip u K c i) volume) ∧
    Summable (fun i => ∫ x in fullStrip u K c i, areaMass u v K c i x) := by
  let f := extStrip u K c
  let S := fullStrip u K c
  let g := fun y => c + (jacobian v y).det/c
  have m := fullMeas hu hp hk
  have d (i) : ∀ x ∈ S i, HasFDerivWithinAt (f i) (fderiv ℝ (f i) x) (S i) x :=
    fun x a => a.2.hasFDerivAt.hasFDerivWithinAt
  have unique {i j} {x y} (a : x ∈ S i) (b : y ∈ S j) (e : f i x = f j y) :
      i = j ∧ x = y := by
    unfold f at e
    rw [(axisExtend hu hp hk hv hc eq i).2 a.1,(axisExtend hu hp hk hv hc eq j).2 b.1] at e
    exact stripUnique hu hp hk hv hc eq a.1 b.1 e
  have inj (i) : InjOn (f i) (S i) := fun _ a _ b e => (unique a b e).2
  have ig : IntegrableOn g (⋃ i, f i '' S i) volume := by
    have j : IntegrableOn g cell volume := plusI (integrable_const (μ := μ) c) ((detInt hv).div_const c)
    refine j.mono_set ?_
    intro y h
    obtain ⟨i,x,a,rfl⟩ := mem_iUnion.mp h
    exact fun j => Ico_subset_Icc_self ((tileUnique _).1 j)
  constructor
  · intro i
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (m i) (d i) (inj i) g).mp
      (ig.mono_set (subset_iUnion (fun j => f j '' S j) i))
  have z := hasSum_integral_iUnion (fun i => measurable_image_of_fderivWithin (m i) (d i) (inj i))
    (fun i j n => disjoint_left.mpr (by
      rintro _ ⟨x,a,rfl⟩ ⟨y,b,e⟩
      exact n (unique a b e.symm).1)) ig
  refine z.summable.congr ?_
  intro i
  exact integral_image_eq_integral_abs_det_fderiv_smul volume (m i) (d i) (inj i) g

def endSum (u v : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (w : ℝ) :=
  dist (endsAt u K c i w).1 (endsAt u K c i w).2 / 2 *
    (edgeM u v K c (i,w,false) + edgeM u v K c (i,w,true))

theorem chartFubini (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (per : AffPer A v) (i : ℕ) :
    IntegrableOn (endSum u v K c i) (lineS u K c i) volume ∧
    (∫ w in lineS u K c i, endSum u v K c i w) =
      ∫ x in fullStrip u K c i, areaMass u v K c i x := by
  let S := lineS u K c i
  let T := fullStrip u K c i
  let f := T.indicator (areaMass u v K c i)
  have mt := fullMeas hu hp hk i
  have ms := (chartOnce hu hk hp).1 i
  have j : Integrable f volume := (integrable_indicator_iff mt).mpr ((massSummable hu hp hk hv hc eq).1 i)
  have k := (planePairMP.integrable_comp_emb planePair.measurableEmbedding).mpr j
  have a : S.indicator (endSum u v K c i) =ᵐ[volume]
      fun w => ∫ r, f (planePair (w,r)) := by
    filter_upwards [aePair (chartDensity hu hp hk hv hc eq per i),
      chartEndpoints hu hp hk hv hc eq i] with w b d
    by_cases h : w ∈ S
    · rw [indicator_of_mem h]
      refine (d h).symm.trans ?_
      rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards [b] with r hr
      rw [planePairEq]
      by_cases m : r ∈ Ioo (radial u K c (i,w,false)) (radial u K c (i,w,true))
      · obtain ⟨q,e⟩ := hr ⟨h,m⟩
        rw [indicator_of_mem m,show f (pair w r) = _ from indicator_of_mem q _]
        exact e.symm
      · have n : pair w r ∉ T := fun l => m l.1.2
        rw [indicator_of_notMem m,show f (pair w r) = 0 from indicator_of_notMem n _]
    · rw [indicator_of_notMem h]
      have z (r) : f (planePair (w,r)) = 0 := by
        rw [planePairEq]
        exact indicator_of_notMem (show pair w r ∉ T from fun m => h m.1.1) _
      simp [z]
  constructor
  · exact (integrable_indicator_iff ms).mp (k.integral_prod_left.congr a.symm)
  rw [← integral_indicator ms,← integral_indicator mt,integral_congr_ae a,
    ← planePairMP.integral_comp' f]
  exact (integral_prod _ k).symm
#print axioms massSummable
#print axioms chartFubini

