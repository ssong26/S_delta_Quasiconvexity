import EChord
open Set MeasureTheory Metric
noncomputable section
namespace Morrey
theorem theorem3 {u : Plane → Plane} {A : Mat} (hu : ContDiff ℝ 1 u) (ha : X A ≤ 1)
    (hp : AffPer A u) {a B β : ℝ} (ha1 : 1 < a) (hab : a ≤ B) (hb : 0 < β) :
    ∃ C > 0, ∃ δ > 0, ∀ c ∈ Icc a B, ∀ K, allowed u c K → ∀ ε : ℝ, 0 < ε → ε < δ →
      volume.real (cell ∩ (released u K c ε ∩ {p | X (jacobian u p) ≤ c-β})) ≤ C*ε := by
  classical
  obtain ⟨D,hD,far⟩ := farMargin hu.continuous ha hp ha1
  obtain ⟨r,hr,loc⟩ := uniformChord hu hb
  obtain ⟨M,hM⟩ := (isBounded_iff_subset_closedBall (0 : Plane)).mp compactCell.isBounded
  have cp : 0 < B := by linarith
  obtain ⟨T,sub,fin,cov⟩ := (isCompact_sphere (0 : Plane) 1).finite_cover_balls
    (show 0 < β/(4*B) by positivity)
  let I := fin.toFinset
  let V := volume.real (closedBall (0 : Plane) (M+r))
  let C := (I.card:ℝ)*(V/r)*(4*D/β)
  refine ⟨max 1 C,lt_max_of_lt_left one_pos,min (β/2) ((a-1)/2),
    lt_min (by linarith) (by linarith),?_⟩
  intro c hc K hk ε he hε
  obtain ⟨small,sm⟩ := lt_min_iff.mp hε
  let s := 4*D/β*ε
  have hs : 0 < s := by unfold s;positivity
  let F := fun e => clearStrip K e r s
  let W := cell ∩ (released u K c ε ∩ {p | X (jacobian u p) ≤ c-β})
  have unit (e) (m : e ∈ T) : ‖e‖ = 1 := by simpa using (mem_sphere.mp (sub m))
  have cover : W ⊆ ⋃ e ∈ I, F e := by
    rintro p ⟨mp,h,low⟩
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
      nlinarith [dist_pos.mpr ne.symm,hc.1]
    let v := (dist q p)⁻¹ • (q-p)
    have nv : ‖v‖ = 1 := by
      unfold v
      rw [norm_smul,← dist_eq_norm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    have vq : p + dist q p • v = q := by
      unfold v
      rw [smul_inv_smul₀ pos.ne']
      abel
    obtain ⟨e,m,n⟩ := mem_iUnion₂.mp (cov (show v ∈ sphere (0 : Plane) 1 by simpa using nv))
    refine mem_iUnion₂.mpr ⟨e,fin.mem_toFinset.mpr m,⟨mp,pk⟩,?_⟩
    intro i hi w
    have z : 0 ≤ (i:ℝ)*ε := by positivity
    have t : 0 ≤ (i:ℝ)*s := hs.le.trans hi
    apply directionalGap hk qk d bad (by linarith [hc.1]) hc.2 hb he nv vq (mem_ball.mp n)
      t (w.trans l.le) hi
    have eq : dist (p+((i:ℝ)*s) • e) p = (i:ℝ)*s := by
      rw [dist_self_add_left,norm_smul,unit e m,mul_one,Real.norm_eq_abs,abs_of_nonneg t]
    simpa only [eq] using loc p mp c low _ (eq.le.trans w)
  have bound : (⋃ e ∈ I, F e) ⊆ cell := by
    intro p m
    obtain ⟨e,_,l⟩ := mem_iUnion₂.mp m
    exact l.1.1
  have l := measureReal_mono (μ := volume) cover
    ((measure_mono bound).trans_lt compactCell.measure_lt_top).ne
  refine (l.trans (measureReal_biUnion_finset_le I F)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
  calc
    _ ≤ ∑ _e ∈ I, V/r*s := Finset.sum_le_sum fun e m =>
      stripPacking hk.1 (unit e (fin.mem_toFinset.mp m)) hr hs hM
    _ = C*ε := by simp only [Finset.sum_const,nsmul_eq_mul,C,s]; ring
#print axioms theorem3
