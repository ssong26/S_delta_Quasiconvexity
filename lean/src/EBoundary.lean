import E2
open Filter Topology Set MeasureTheory
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {A : Mat} {c : ℝ} {K : Set Plane}
theorem jacOp (x : Plane) : ‖fderiv ℝ u x‖ ≤ X (jacobian u x) := by
  let B := fderiv ℝ u x
  have eq (z : Plane) : action (jacobian u x) z = B z := by
    have e : z 0 • e0 + z 1 • e1 = z := by
      ext i;fin_cases i <;> simp [e0,e1,pair]
    conv => rhs;rw [← e]
    rw [map_add,map_smul,map_smul]
    ext i
    fin_cases i <;> simp [B,action,pair,jacobian] <;> ring
  apply B.opNorm_le_bound (Xnn _)
  intro z
  rw [← eq]
  exact (spectral _ _ (Xnn _)).mpr le_rfl _
theorem tightFrontier (hu : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K)
    (full : ∀ x, (∀ q ∈ K, 0 ≤ slack u c x q) → x ∈ K)
    {p : Plane} (h : p ∈ frontier K) (hx : X (jacobian u p) < c) :
    ∃ q ∈ K, q ≠ p ∧ slack u c p q = 0 := by
  have m : p ∈ K := hk.1.closure_eq ▸ (show p ∈ closure K from h.1)
  have freq : ∃ᶠ x in 𝓝 p, x ∉ K := by
    intro a
    exact h.2 (mem_interior_iff_mem_nhds.mpr (by simpa using a))
  obtain ⟨D,hD,far⟩ := farMargin hu.continuous ha hp hc
  obtain ⟨x,tx,s⟩ := exists_seq_forall_of_frequently
    (freq.and_eventually (Metric.ball_mem_nhds p one_pos))
  have bad (n) : ∃ q ∈ K, slack u c (x n) q < 0 := by
    by_contra! l
    exact (s n).1 (full _ l)
  choose q mq neg using bad
  have bd (n) : q n ∈ Metric.closedBall p (D+1) := by
    have a : dist (x n) (q n) < D := by
      by_contra! l
      have b := neg n
      unfold slack at b
      nlinarith [far _ _ l,dist_nonneg (x := x n) (y := q n)]
    have b : dist (x n) p < 1 := (s n).2
    rw [Metric.mem_closedBall,dist_comm]
    linarith [dist_triangle p (x n) (q n),dist_comm (x n) p]
  obtain ⟨y,_,σ,hs,tq⟩ := (isCompact_closedBall p (D+1)).tendsto_subseq bd
  have my := hk.1.mem_of_tendsto tq (Eventually.of_forall fun n => mq (σ n))
  have t := tx.comp hs.tendsto_atTop
  refine ⟨y,my,?_,?_⟩
  · rintro rfl
    have a := (hu.continuous_fderiv one_ne_zero).norm
    obtain ⟨r,hr,b⟩ := Metric.eventually_nhds_iff.mp
      ((a.tendsto _).eventually (gt_mem_nhds ((jacOp (u := u) _).trans_lt hx)))
    obtain ⟨n,l,w⟩ := ((t.eventually (Metric.ball_mem_nhds _ hr)).and
      (tq.eventually (Metric.ball_mem_nhds _ hr))).exists
    have e := (convex_ball _ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hu.differentiable one_ne_zero z) (fun z hz => (b hz).le) w l
    apply (not_le.mpr (neg (σ n)))
    unfold slack
    rw [dist_eq_norm,dist_eq_norm]
    exact sub_nonneg.mpr e
  · have l := (t.dist tq).const_mul c
    have w := (hu.continuous.continuousAt.tendsto.comp t).dist
      (hu.continuous.continuousAt.tendsto.comp tq)
    apply le_antisymm (le_of_tendsto (l.sub w) (Eventually.of_forall fun n => (neg (σ n)).le))
    exact sub_nonneg.mpr (by simpa only [Real.coe_toNNReal _ (show 0 ≤ c by linarith)]
      using hk.2.2.dist_le_mul p m y my)
#print axioms jacOp
#print axioms tightFrontier

