import MPlane
import EReg
import FPay
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey

theorem unitTileMeas : MeasurableSet unitTile := by
  unfold unitTile
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

theorem cellTile : (cell : Set Plane) =ᵐ[volume] unitTile := by
  have sub : unitTile ⊆ cell := fun p h i => ⟨(h i).1,(h i).2.le⟩
  refine (ae_eq_of_subset_of_measure_ge sub ?_ unitTileMeas.nullMeasurableSet ?_).symm
  · have a := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
    have c1 : volume (cell : Set Plane) = volume (Set.pi univ fun _ : Fin 2 => Icc (0:ℝ) 1) := by
      rw [← a.measure_preimage cellMeas.nullMeasurableSet]
      congr 1;ext p;simp [cell,-Set.pi_univ_Icc]
    have c2 : volume (unitTile : Set Plane) = volume (Set.pi univ fun _ : Fin 2 => Ico (0:ℝ) 1) := by
      rw [← a.measure_preimage unitTileMeas.nullMeasurableSet]
      congr 1;ext p;simp [unitTile,Set.mem_pi]
    rw [c1,c2,Real.volume_pi_Ico,volume_pi_pi]
    simp
  · refine ne_top_of_le_ne_top ?_ (measure_mono (show (cell : Set Plane) ⊆ closedBall 0 2 from ?_))
    · exact (isCompact_closedBall (0:Plane) 2).measure_ne_top
    · intro p h
      rw [mem_closedBall_zero_iff,EuclideanSpace.norm_eq,Real.sqrt_le_left (by norm_num)]
      simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
      nlinarith [(h 0).1,(h 0).2,(h 1).1,(h 1).2]

theorem foldL {g : Plane → ℝ≥0∞} (per : ∀ x (n : Z), g (x+shift n) = g x) (I : Set Plane) :
    ∑' n : Z, ∫⁻ x in unitTile ∩ (fun p => p+shift n) ⁻¹' I, g x ≤ ∫⁻ x in I, g x := by
  let T := fun n : Z => (fun p : Plane => p-shift n) ⁻¹' unitTile
  have mT (n) : MeasurableSet (T n) := unitTileMeas.preimage (by fun_prop)
  have dis : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j ne
    refine disjoint_left.mpr fun x a b => ne ?_
    funext k
    have a1 := a k
    have b1 := b k
    simp only [shift,PiLp.sub_apply,mem_Ico] at a1 b1
    have h1 : (i k:ℝ) < j k+1 := by linarith
    have h2 : (j k:ℝ) < i k+1 := by linarith
    have h1' : i k < j k+1 := by exact_mod_cast h1
    have h2' : j k < i k+1 := by exact_mod_cast h2
    omega
  have e (n : Z) : ∫⁻ x in unitTile ∩ (fun p => p+shift n) ⁻¹' I, g x = ∫⁻ x in T n, g x ∂(volume.restrict I) := by
    rw [Measure.restrict_restrict (mT n)]
    have mp := measurePreserving_add_right (volume : Measure Plane) (shift n)
    have q := mp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (shift n)) g (T n ∩ I)
    rw [← q]
    have : (fun x : Plane => x+shift n) ⁻¹' (T n ∩ I) = unitTile ∩ (fun p => p+shift n) ⁻¹' I := by
      ext x;simp [T]
    rw [this]
    simp only [per]
  simp only [e]
  rw [← lintegral_iUnion mT dis]
  exact setLIntegral_le_lintegral _ _

theorem foldDebit {u : Plane → Plane} {k : NNReal} {A : Mat} {c ε : ℝ} (hu : LipschitzWith k u)
    (hs : ContDiff ℝ ∞ u) (hp : AffPer A u) (he : 0 < ε) {ι : Type*} [Fintype ι] (I : ι → Set Plane)
    (ig : ∀ i, IntegrableOn (lossG u c) (I i)) {H : Set Plane}
    (cov : ∀ p ∈ H ∩ cell, ∃ i, ∃ n : Z, p+shift n ∈ I i) :
    debit u c ε H ≤ ∑ i, (∫ x in I i, lossG u c x)/ε := by
  have cg : Continuous (lossG u c) := by
    have cj := jacSmooth (u := u) (hs.of_le (by simp))
    exact continuous_const.max (gcC.comp (f := fun x => (c,jacobian u x)) (by fun_prop)).neg
  have nn (x) : 0 ≤ lossG u c x := le_max_left _ _
  let J := cell ∩ ⋃ i, ⋃ n : Z, (fun p => p+shift n) ⁻¹' I i
  have cb : (cell : Set Plane) ⊆ closedBall 0 2 := by
    intro p h
    rw [mem_closedBall_zero_iff,EuclideanSpace.norm_eq,Real.sqrt_le_left (by norm_num)]
    simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
    nlinarith [(h 0).1,(h 0).2,(h 1).1,(h 1).2]
  have iJ : IntegrableOn (lossG u c) J :=
    (cg.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) 2)).mono_set (inter_subset_left.trans cb)
  refine (debitEnvelope hu he (I := J) (fun p m => ?_) iJ).trans ?_
  · obtain ⟨i,n,h⟩ := cov p m
    exact ⟨m.2,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨n,h⟩⟩⟩
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ he.le
  change ∫ x in J, lossG u c x ≤ _
  let G := fun x => ENNReal.ofReal (lossG u c x)
  have per (x) (n : Z) : G (x+shift n) = G x := by
    unfold G lossG;rw [jacPeriodic (hs.of_le (by simp)) hp]
  have key : ∫⁻ x in J, G x ≤ ∑ i, ∫⁻ x in I i, G x := by
    have s1 : J =ᵐ[volume] (unitTile ∩ ⋃ i, ⋃ n : Z, (fun p => p+shift n) ⁻¹' I i : Set Plane) :=
      ae_eq_set_inter cellTile (by rfl)
    rw [Measure.restrict_congr_set s1,inter_iUnion]
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inter_iUnion]
    exact (lintegral_iUnion_le _ _).trans (foldL per (I i))
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => integral_nonneg nn),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg nn),
    ofReal_integral_eq_lintegral_ofReal iJ (Eventually.of_forall nn)]
  refine key.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact (ofReal_integral_eq_lintegral_ofReal (ig i) (Eventually.of_forall nn)).symm
#print axioms foldDebit
