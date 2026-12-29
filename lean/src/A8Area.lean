import A8High
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
theorem highArea8 {u : Plane → Plane} {A : Mat} (hu : ContDiff ℝ ∞ u) (ha : X A ≤ 1)
    (hp : AffPer A u) {a B γ : ℝ} (ha1 : 1 < a) (hab : a ≤ B) (hg : 0 < γ) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ Icc a B, ∀ K, allowed u c K →
      (∀ x ∈ K, X (jacobian u x) ≤ c) → ∀ ε β : ℝ, 0 < ε → ε < δ →
      volume.real (high8 u c ε β γ K) ≤ C*ε := by
  classical
  obtain ⟨D,hD,far⟩ := farMargin hu.continuous ha hp ha1
  obtain ⟨r,hr,loc⟩ := highExit8 hu ha1 hab hg
  obtain ⟨M,hM⟩ := (isBounded_iff_subset_closedBall (0 : Plane)).mp compactCell.isBounded
  have cp : 0 < B := by linarith
  obtain ⟨T,sub,fin,cov⟩ := (isCompact_sphere (0 : Plane) 1).finite_cover_balls
    (show 0 < γ/(4*B) by positivity)
  let I := fin.toFinset
  let V := volume.real (closedBall (0 : Plane) (M+r))
  let C := (I.card:ℝ)*(V/r)*(4*D/γ)
  refine ⟨max 1 C,lt_max_of_lt_left one_pos,min (γ/2) ((a-1)/2),
    lt_min (by linarith) (by linarith),?_⟩
  intro c hc K hk reg ε β he hε
  obtain ⟨small,sm⟩ := lt_min_iff.mp hε
  let s := 4*D/γ*ε
  have hs : 0 < s := by unfold s;positivity
  let F := fun e => clearStrip K e r s
  let W := high8 u c ε β γ K
  have unit (e) (m : e ∈ T) : ‖e‖ = 1 := by simpa using (mem_sphere.mp (sub m))

  have cover : W ⊆ ⋃ e ∈ I, F e := by
    rintro p ⟨q,m,g⟩
    have ec : ε < c := by linarith [hc.1]
    have n : p ≠ q := (pair8Nonzero ec m).1
    have pk : p ∈ K := m.1.1.1.1
    have d : dist p q ≤ D := by
      by_contra! w
      have bad : slack u c p q < ε*dist p q := m.2.2
      unfold slack at bad
      nlinarith [far p q w.le,dist_pos.mpr n,hc.1]
    obtain ⟨e,b,l⟩ := mem_iUnion₂.mp (cov (show -rayDir p q ∈ sphere (0:Plane) 1 by
      simpa [mem_sphere] using rayUnit n))
    refine mem_iUnion₂.mpr ⟨e,fin.mem_toFinset.mpr b,⟨m.1.2,pk⟩,?_⟩
    intro i j k
    exact loc c hc K hk ε β he ec small (p,q) m (reg p pk) g D hD d e (unit e b)
      (mem_ball.mp l).le _ ⟨j,k⟩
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
#print axioms highArea8

