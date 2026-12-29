import HFubini
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
theorem endpointCount (S : ℕ → Set ℝ) (f : EndIndex → ENNReal) :
    (∫⁻ z in activeEnds S, f z ∂(Measure.count.prod (volume.prod Measure.count))) =
    ∑' i, ((∫⁻ w in S i, f (i,w,false)) + (∫⁻ w in S i, f (i,w,true))) := by
  rw [show (Measure.count : Measure ℕ) = Measure.sum Measure.dirac from rfl,
    Measure.prod_sum_left,Measure.restrict_sum_of_countable,lintegral_sum_measure]
  apply tsum_congr
  intro i
  have emb : MeasurableEmbedding (Prod.mk i : ℝ × Bool → EndIndex) :=
    measurableEmbedding_prodMk_left i
  rw [Measure.dirac_prod,emb.restrict_map,emb.lintegral_map,
    show (Measure.count : Measure Bool) = Measure.sum Measure.dirac from rfl,
    Measure.prod_sum_right,Measure.restrict_sum_of_countable,lintegral_sum_measure]
  have g (j : Bool) : MeasurableEmbedding (fun w : ℝ => (w,j)) :=
    MeasurableEmbedding.id.prodMk_right j
  simp only [Measure.prod_dirac,(g _).restrict_map,(g _).lintegral_map]
  rw [tsum_fintype,Fintype.sum_bool,add_comm]
  rfl

theorem countMass (u v : Plane → Plane) (K : Set Plane) (c : ℝ) :
    lineMass u v K c univ =
      ∑' i, ((∫⁻ w in lineS u K c i, ENNReal.ofReal
        (dist (endsAt u K c i w).1 (endsAt u K c i w).2 * edgeM u v K c (i,w,false))) +
        (∫⁻ w in lineS u K c i, ENNReal.ofReal
        (dist (endsAt u K c i w).1 (endsAt u K c i w).2 * edgeM u v K c (i,w,true)))) := by
  unfold lineMass endWeight
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,endpointCount]
  apply tsum_congr
  intro i
  simp [bothEnds,lineMark,mark,opposite,dist_eq_norm,lineS,← eDist_eq_eNorm_sub,edist_comm]
#print axioms endpointCount
#print axioms countMass


