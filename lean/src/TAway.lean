import TFare
open Filter Topology Set MeasureTheory Metric
noncomputable section
namespace Morrey
def secondFar (u : Plane → Plane) (K : Set Plane) (c ξ β ε : ℝ) :=
  cell ∩ (farPart u K c ξ ε β ∩ cutA u K c ξ ε)

theorem secondAway {u : Plane → Plane} {K : Set Plane} {A : Mat} {c ξ β C : ℝ}
    (hu : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c)
    (hk : allowed u c K) (hξ : 0 < ξ) (hb : 0 < β) (hC : 0 < C) (p : Plane) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ secondFar u K c ξ β ε, C*ε < dist x p := by
  obtain ⟨D,hD,far⟩ := farMargin hu.continuous ha hp hc
  obtain ⟨r,hr,loc⟩ := uniformChord hu hb
  by_contra bad
  obtain ⟨b,t,h⟩ := exists_seq_forall_of_frequently ((not_eventually.mp bad).and_eventually
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (half_pos hb) (half_pos (sub_pos.mpr hc)))))))
  have w (n) : ∃ x ∈ secondFar u K c ξ β (b n), dist x p ≤ C*b n := by
    have l := (h n).1
    push Not at l
    exact l
  choose x m near using w
  have t0 := t.mono_right nhdsWithin_le_nhds
  have tx : Tendsto x atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) near (by simpa using t0.const_mul C)
  have pair (n) : ∃ y ∈ cutA u K c ξ (b n), y ≠ x n ∧
      slack u c (x n) y < b n * dist (x n) y := by
    have l : x n ∈ released u (cutA u K c ξ (b n)) c (b n) :=
      ⟨(m n).2.2,(m n).2.1.1.2⟩
    exact ((releaseIff _ _).mp l).2
  choose y my ne less using pair
  have bounds (n) : r ≤ dist (x n) (y n) ∧ dist (x n) (y n) ≤ D := by
    have z := less n
    unfold slack at z
    have v := dist_pos.mpr (ne n).symm
    obtain ⟨l,g⟩ := lt_min_iff.mp (h n).2.2
    constructor
    · by_contra! a
      have f := loc _ (m n).1 c (m n).2.1.2 (y n) (by rw [dist_comm];exact a.le)
      rw [dist_comm (u (y n)),dist_comm (y n)] at f
      nlinarith
    · by_contra! a
      nlinarith [far _ _ a.le]
  have bounded (n) : y n ∈ closedBall p (D+C*β) := by
    have l := (lt_min_iff.mp (h n).2.2).1
    rw [mem_closedBall,dist_comm]
    linarith [dist_triangle p (x n) (y n),dist_comm p (x n),near n,(bounds n).2,
      mul_lt_mul_of_pos_left (show b n < β by linarith) hC]
  obtain ⟨q,_,σ,hs,ty⟩ := (isCompact_closedBall _ _).tendsto_subseq bounded
  have a := tx.comp hs.tendsto_atTop
  have l := a.dist ty
  have mp := hk.1.mem_of_tendsto tx (Eventually.of_forall fun n => (m n).2.2.1)
  have mq := hk.1.mem_of_tendsto ty (Eventually.of_forall fun n => (my (σ n)).1)
  have pn := dist_pos.mp (hr.trans_le (ge_of_tendsto l (Eventually.of_forall fun n => (bounds (σ n)).1)))
  have z : slack u c p q = 0 := by
    have d := (l.const_mul c).sub ((hu.continuous.continuousAt.tendsto.comp a).dist
      (hu.continuous.continuousAt.tendsto.comp ty))
    have e := le_of_tendsto_of_tendsto d ((t0.comp hs.tendsto_atTop).mul l)
      (Eventually.of_forall fun n => (less (σ n)).le)
    rw [zero_mul] at e
    exact le_antisymm e (sub_nonneg.mpr (by simpa only [Real.coe_toNNReal _ (show 0 ≤ c by linarith)] using (hk.2.2.dist_le_mul p mp q mq)))
  obtain ⟨δ,d,g⟩ := far3eLocal hu (by linarith) hξ mp mq pn z hC
  obtain ⟨n,j,k⟩ := ((a.eventually (ball_mem_nhds _ d)).and (ty.eventually (ball_mem_nhds _ d))).exists
  exact (less (σ n)).not_ge (g _ (h _).2.1 _ (m _).2.2 _ (my _) j k (near _))

#print axioms secondAway

