import KTilt
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}

set_option maxHeartbeats 1600000 in
theorem sigmaCompact (hs : ContDiff ℝ ∞ u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (reg : ∀ q ∈ K, X (jacobian u q) ≤ c)
    (k : IsCompact S) (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s))
    (trans : ∀ s ∈ S, ∀ t : Plane, ‖t‖ = 1 → ‖fderiv ℝ u s t‖ = c →
      fderiv ℝ (fun y => X (jacobian u y)) s t ≠ 0) :
    ∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ side γ : ℝ, γ ≤ m →
      IsCompact (sigmaGraph u K S c side γ) ∧
      ∀ z ∈ sigmaGraph u K S c side γ, r ≤ dist z.1 z.2 ∧ m ≤ |levelDir u z.1 z.2| := by
  have cp := one_pos.trans hc
  obtain ⟨m,hm,a⟩ := tiltTransverse hs hc k lev gap trans
  obtain ⟨r,hr,g⟩ := transverseLength hs k cp hm lev gap
  obtain ⟨D,hD,b⟩ := farMargin hs.continuous ha hp hc
  obtain ⟨M,l⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp k.isBounded
  let T := {z ∈ S ×ˢ (K ∩ closedBall (0:Plane) (D+M)) |
    r ≤ dist z.1 z.2 ∧ slack u c z.1 z.2 = 0}
  have hu := hs.continuous
  have kt : IsCompact T := (k.prod ((isCompact_closedBall _ _).inter_left hk)).inter_right
    ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).inter
      (isClosed_eq (by unfold slack;fun_prop) continuous_const))
  refine ⟨m,hm,r,hr,?_⟩
  intro side γ hγ
  have lower (z) (e : z ∈ sigmaGraph u K S c side γ) :
      r ≤ dist z.1 z.2 ∧ m ≤ |levelDir u z.1 z.2| := by
    obtain ⟨s,q,n,w,_,f⟩ := e
    have y := a _ s _ n w (f.trans hγ)
    exact ⟨g _ s _ n (reg _ q) w y,y⟩
  refine ⟨?_,lower⟩
  have nd (z) (e : z ∈ T) : z.1 ≠ z.2 ∧ u z.1 ≠ u z.2 :=
    ⟨dist_pos.mp (hr.trans_le e.2.1),dist_pos.mp ((mul_pos cp (hr.trans_le e.2.1)).trans_eq
      (sub_eq_zero.mp e.2.2))⟩
  have dr (z) (e : z ∈ T) : ContinuousAt (fun p : Plane × Plane => rayDir p.1 p.2) z := by
    have n := (dist_pos.mpr (nd z e).1).ne'
    unfold rayDir;fun_prop
  have f : ContinuousOn (fun z : Plane × Plane => side*levelDir u z.1 z.2) T := by
    intro z e
    have j := (levelSmooth hs (gap _ e.1.1)).continuousAt_fderiv one_ne_zero
    exact (continuousAt_const.mul ((j.comp continuousAt_fst).clm_apply (dr z e))).continuousWithinAt
  have y : ContinuousOn (fun z : Plane × Plane => tilt u c z.1 z.2) T := by
    intro z e
    have n := (dist_pos.mpr (nd z e).1).ne'
    have v := (dist_pos.mpr (nd z e).2).ne'
    have j := hs.continuous_fderiv (by simp)
    apply ContinuousAt.continuousWithinAt
    unfold tilt rayDir;fun_prop
  have eq : sigmaGraph u K S c side γ =
      {z ∈ T | 0 ≤ side*levelDir u z.1 z.2} ∩ {z ∈ T | tilt u c z.1 z.2 ≤ γ} := by
    ext z
    constructor
    · intro e
      have d := (lower z e).1
      obtain ⟨s,q,n,w,v,j⟩ := e
      have u1 : dist z.1 z.2 ≤ D := by
        by_contra! o
        nlinarith [b _ _ o.le,sub_eq_zero.mp w]
      have mt : z ∈ T := ⟨⟨s,q,mem_closedBall.mpr (by
        linarith [dist_triangle z.2 z.1 0,dist_comm z.1 z.2,mem_closedBall.mp (l s)])⟩,d,w⟩
      exact ⟨⟨mt,v⟩,mt,j⟩
    · rintro ⟨⟨e,v⟩,_,j⟩
      exact ⟨e.1.1,e.1.2.1,(nd z e).1,e.2.2,v,j⟩
  rw [eq]
  exact kt.of_isClosed_subset ((kt.isClosed.isClosed_le continuousOn_const f).inter
    (kt.isClosed.isClosed_le y continuousOn_const)) (fun _ h => h.1.1)
#print axioms sigmaCompact
