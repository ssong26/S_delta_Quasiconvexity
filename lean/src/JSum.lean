import JGlue
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem endAE (S : ℕ → Set ℝ) (P : EndIndex → Prop) :
    (∀ᵐ z ∂(Measure.count.prod ((volume : Measure ℝ).prod Measure.count)).restrict (activeEnds S), P z) ↔
    ∀ i j, ∀ᵐ w ∂volume.restrict (S i), P (i,w,j) := by
  rw [show (Measure.count : Measure ℕ) = Measure.sum Measure.dirac from rfl,
    Measure.prod_sum_left,Measure.restrict_sum_of_countable,Measure.ae_sum_iff]
  apply forall_congr'
  intro i
  have emb : MeasurableEmbedding (Prod.mk i : ℝ × Bool → EndIndex) :=
    measurableEmbedding_prodMk_left i
  rw [Measure.dirac_prod,emb.restrict_map,emb.ae_map_iff,
    show (Measure.count : Measure Bool) = Measure.sum Measure.dirac from rfl,
    Measure.prod_sum_right,Measure.restrict_sum_of_countable,Measure.ae_sum_iff]
  apply forall_congr'
  intro j
  have g : MeasurableEmbedding (fun w : ℝ => (w,j)) :=
    MeasurableEmbedding.id.prodMk_right j
  rw [Measure.prod_dirac,g.restrict_map,g.ae_map_iff]
  rfl

theorem endImage (S : ℕ → Set ℝ) (ms : ∀ i, MeasurableSet (S i))
    (T : Set EndIndex) (mt : MeasurableSet T)
    (f : EndIndex → ℝ) (d : EndIndex → ℝ)
    (bound : ∀ i j, ∀ W : Set ℝ, MeasurableSet W → W ⊆ S i →
      (∀ w ∈ W, (i,w,j) ∈ T) →
      volume ((fun w => f (i,w,j)) '' W) ≤ ∫⁻ w in W, ENNReal.ofReal (d (i,w,j))) :
    volume (f '' (T ∩ activeEnds S)) ≤
      ∫⁻ z in T, ENNReal.ofReal (d z) ∂(Measure.count.prod ((volume : Measure ℝ).prod Measure.count)).restrict (activeEnds S) := by
  let W := fun i j => (fun w : ℝ => (i,w,j)) ⁻¹' T ∩ S i
  let B := fun i j => (fun w => f (i,w,j)) '' W i j
  have sub : f '' (T ∩ activeEnds S) ⊆ ⋃ i, B i false ∪ B i true := by
    rintro _ ⟨⟨i,w,j⟩,m,rfl⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    cases j
    · exact Or.inl ⟨w,m,rfl⟩
    · exact Or.inr ⟨w,m,rfl⟩
  rw [← lintegral_indicator mt,endpointCount]
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun i => ?_))
  have h (j : Bool) : volume (B i j) ≤
      ∫⁻ w in S i, T.indicator (fun z => ENNReal.ofReal (d z)) (i,w,j) := by
    have a : Measurable (fun w : ℝ => (i,w,j)) := by fun_prop
    refine (bound i j (W i j) ((mt.preimage a).inter (ms i)) inter_subset_right (fun _ m => m.1)).trans_eq ?_
    rw [show (fun w : ℝ => T.indicator (fun z => ENNReal.ofReal (d z)) (i,w,j)) =
      ((fun w : ℝ => (i,w,j)) ⁻¹' T).indicator (fun w => ENNReal.ofReal (d (i,w,j))) from rfl,
      lintegral_indicator (mt.preimage a),Measure.restrict_restrict (mt.preimage a)]
  exact (measure_union_le _ _).trans (add_le_add (h false) (h true))
#print axioms endAE
#print axioms endImage
