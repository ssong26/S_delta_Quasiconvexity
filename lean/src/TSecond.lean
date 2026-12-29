import TEdge
open Filter Topology MeasureTheory Metric Set
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {A : Mat} {c ξ β : ℝ} {K : Set Plane}
theorem secondArea (hu : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c)
    (hk : allowed u c K) (hξ : 0 < ξ) (hξ' : ξ < 1/2) (hb : 0 < β) :
    Tendsto (fun ε => volume.real (secondFar u K c ξ β ε)/ε) (𝓝[>] 0) (𝓝 0) := by
  classical
  obtain ⟨D,hD,far⟩ := farMargin hu.continuous ha hp hc
  obtain ⟨r,hr,loc⟩ := uniformChord hu hb
  have cp : 0 < c := by linarith
  obtain ⟨T,sub,fin,cov⟩ := (isCompact_sphere (0 : Plane) 1).finite_cover_balls
    (show 0 < β/(4*c) by positivity)
  let I := fin.toFinset
  let C := 4*D/β
  have hC : 0 < C := by unfold C;positivity
  let W := secondFar u K c ξ β
  let F := fun ε e => W ε ∩ edge K e r (C*ε)
  have m (ε) : MeasurableSet (W ε) := compactCell.measurableSet.inter
    (((hk.1.measurableSet.diff (cutAllowed hu.continuous hp hk ξ ε).1.measurableSet).inter
      (farMeas u c β)).inter (trimAllowed hu.continuous hp hk.1 hk.2.1 _).1.measurableSet)
  have unit (e) (m : e ∈ T) : ‖e‖ = 1 := by simpa using (mem_sphere.mp (sub m))
  have lim : Tendsto (fun ε => ∑ e ∈ I, volume.real (F ε e) / ε) (𝓝[>] 0) (𝓝 0) := by
    have l := tendsto_finsetSum I (fun e he =>
      edgeLimit hk.1 (unit _ (fin.mem_toFinset.mp he)) hr hC W m
        (fun _ _ w => ⟨w.1,w.2.2.1⟩) (secondAway hu ha hp hc hk hξ hb hC))
    simpa only [Finset.sum_const_zero] using l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [self_mem_nhdsWithin] with ε p
    exact div_nonneg measureReal_nonneg (le_of_lt p)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hb)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (sub_pos.mpr hc)))] with ε h0 small sm
  have he : 0 < ε := h0
  have cover : W ε ⊆ ⋃ e ∈ I, F ε e := by
    intro p w
    have mp := w.1
    have low := w.2.1.2
    have h := cutRelease hξ' he w.2.1.1
    obtain ⟨pk,q,qk,ne,bad⟩ := (releaseIff p ε).mp h
    have pos := dist_pos.mpr ne
    have l : r < dist q p := by
      by_contra! h
      have b := loc p mp c low q h
      rw [dist_comm (u q),dist_comm q p] at b
      nlinarith [dist_pos.mpr ne.symm]
    have d : dist q p ≤ D := by
      by_contra! h
      have b := far q p h.le
      rw [dist_comm (u q),dist_comm q p] at b
      nlinarith [dist_pos.mpr ne.symm]
    let v := (dist q p)⁻¹ • (q-p)
    have nv : ‖v‖ = 1 := by
      unfold v
      rw [norm_smul,← dist_eq_norm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    have vq : p + dist q p • v = q := by
      unfold v
      rw [smul_inv_smul₀ pos.ne']
      abel
    obtain ⟨e,m,n⟩ := mem_iUnion₂.mp (cov (show v ∈ sphere (0 : Plane) 1 by simpa using nv))

    refine mem_iUnion₂.mpr ⟨e,fin.mem_toFinset.mpr m,w,?_⟩
    intro t ht
    have pos := (mul_pos hC he).le.trans ht.1
    apply directionalGap hk qk d bad cp le_rfl hb he nv vq (mem_ball.mp n)
      pos (ht.2.trans l.le) ht.1
    have eq : dist (p+t • e) p = t := by
      rw [dist_self_add_left,norm_smul,unit e m,mul_one,Real.norm_eq_abs,abs_of_nonneg pos]
    simpa only [eq] using loc p mp c low _ (eq.le.trans ht.2)
  have b : (⋃ e ∈ I, F ε e) ⊆ cell := by
    intro p h
    obtain ⟨_,_,w⟩ := mem_iUnion₂.mp h
    exact w.1.1
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right ((measureReal_mono cover
    ((measure_mono b).trans_lt compactCell.measure_lt_top).ne).trans
    (measureReal_biUnion_finset_le I (F ε))) he.le
theorem far3e {k : NNReal} (hl : LipschitzWith k u) (hu : ContDiff ℝ 1 u)
    (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c)
    (hk : allowed u c K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (hξ : 0 < ξ) (hξ' : ξ < 1/2) (hb : 0 < β) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε (farPart u K c ξ ε β ∩ cutA u K c ξ ε) ≤ t := by
  have l := (secondArea hu ha hp hc hk hξ hξ' hb).mul_const (2*c^2)
  rw [zero_mul] at l
  filter_upwards [l.eventually (gt_mem_nhds ht),self_mem_nhdsWithin] with ε a b
  let S := farPart u K c ξ ε β ∩ cutA u K c ξ ε
  have m : MeasurableSet S :=
    ((hk.1.measurableSet.diff (cutAllowed hu.continuous hp hk ξ ε).1.measurableSet).inter
      (farMeas u c β)).inter (trimAllowed hu.continuous hp hk.1 hk.2.1 _).1.measurableSet
  have g : (∫ p in S, -Gc c (jacobian u p) ∂μ) ≤ ∫ _ in S, 2*c^2 ∂μ := by
    have i : Integrable (fun p => -Gc c (jacobian u p)) μ := (gcInt c hl).neg
    apply setIntegral_mono_on i.integrableOn (integrable_const _).integrableOn m
    intro p h
    nlinarith [(lossBound c _ (reg p h.2.1)).2,Xnn (jacobian u p)]
  rw [setIntegral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply m,inter_comm] at g
  apply le_trans _ a.le
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right g (le_of_lt b)
#print axioms secondArea
#print axioms far3e
