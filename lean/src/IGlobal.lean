import GSlice
import GEndpoint
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}

theorem globalChord (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (hb : 0 < β) :
    ∃ r > 0, ∀ p : Plane, ∀ c, X (jacobian u p) ≤ c-β →
      ∀ z, dist z p ≤ r → dist (u z) (u p) ≤ (c-β/2)*dist z p := by
  obtain ⟨r,hr,j⟩ := uniformChord hs hb
  refine ⟨r,hr,?_⟩
  intro p d a z b
  obtain ⟨n,h⟩ := repCell p
  have w := j _ h d (by rwa [jacPeriodic hs hp]) (z+shift n) (by rwa [dist_add_right])
  rwa [hp,hp,dist_add_right,dist_add_right] at w

theorem globalGap (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (ha : X A ≤ 1) (hp : AffPer A u) (hb : 0 < β) :
    ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ (e : Facing) (p q : Plane), X (jacobian u p) ≤ c-β → q ∈ K → p ≠ q →
      dist (rayDir p q) (e.1 : Plane) ≤ β/(4*c) → slack u c p q < ε*dist p q →
      ∀ t : ℝ, C*ε ≤ t → t ≤ r → p-t • (e.1 : Plane) ∉ K := by
  obtain ⟨r,hr,D,hD,g⟩ := releaseGap hs hc hk ha hp hb
  refine ⟨r,hr,4*D/β,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (lt_min (half_pos hb) (half_pos (sub_pos.mpr hc))))] with ε he h
  intro e p q a b n j k t l m z
  obtain ⟨i,w⟩ := repCell p
  apply g ε he h e _ (q+shift i) w (by rwa [jacPeriodic hs hp]) (hk.2.1 _ b i)
    (by simpa using n) (by simpa only [rayDir,dist_add_right,add_sub_add_right_eq_sub] using j)
    (by simpa only [slack,hp p i,hp q i,dist_add_right] using k) t l m
  rw [add_sub_right_comm]
  exact hk.2.1 _ z i
#print axioms globalChord
#print axioms globalGap
set_option maxHeartbeats 900000 in
theorem sharpGlobal (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (hξ : 0 < ξ) (hξ' : ξ < 1/2)
    {p : Plane} (pc : p ∈ cell) (mp : p ∈ K) (e : Facing) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (budget : (1/2+ξ)*sliceW u K c β e p < R) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r : ℝ, 0 ≤ r → r ≤ C*ε →
      let x := p+r • (e.1 : Plane)
      X (jacobian u x) ≤ c-β → ∀ y ∈ K, x ≠ y →
      rayDir x y ∈ closedBall (e.1 : Plane) (min e.2 (β/(4*c))) →
      slack u c x y < (1/2+ξ)*ε*dist x y → r < R*ε := by
  obtain ⟨D,hD,far⟩ := farMargin hs.continuous ha hp hc
  obtain ⟨ρ,hρ,loc⟩ := globalChord hs hp hb
  have he := mem_sphere_zero_iff_norm.mp e.1.property
  by_contra bad
  obtain ⟨b,t,h⟩ := exists_seq_forall_of_frequently ((not_eventually.mp bad).and_eventually
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (half_pos hb) (half_pos (sub_pos.mpr hc)))))))
  have w (n) := (h n).1
  dsimp only at w
  push Not at w
  choose r r0 r1 bound y my ne arc less ge using w
  let x := fun i => p + r i • (e.1 : Plane)
  have t0 := t.mono_right nhdsWithin_le_nhds
  have tr := squeeze_zero r0 r1 (by simpa using t0.const_mul C)
  have tx : Tendsto x atTop (𝓝 p) := by
    simpa [x] using (tendsto_const_nhds (x := p)).add (tr.smul (tendsto_const_nhds (x := (e.1 : Plane))))
  have bounds (i) : ρ ≤ dist (x i) (y i) ∧ dist (x i) (y i) ≤ D := by
    have z : c*dist (x i) (y i)-dist (u (x i)) (u (y i)) < b i * dist (x i) (y i) :=
      (less i).trans_le (mul_le_mul_of_nonneg_right
        (by nlinarith [(h i).2.1] : (1/2+ξ)*b i ≤ b i) dist_nonneg)
    have a : 0 < dist (x i) (y i) := dist_pos.mpr (ne i)
    obtain ⟨l,g⟩ := lt_min_iff.mp (h i).2.2
    constructor
    · by_contra! k
      have f := loc (x i) c (bound i) (y i) (by rw [dist_comm];exact k.le)
      rw [dist_comm (u (y i)),dist_comm (y i)] at f
      nlinarith
    · by_contra! k
      nlinarith [far _ _ k.le]
  have bounded (i) : y i ∈ closedBall p (D+C*β) := by
    have l := (lt_min_iff.mp (h i).2.2).1
    have a : dist (x i) p = r i := by
      rw [show x i = p+r i • (e.1 : Plane) from rfl,dist_self_add_left,norm_smul,he,
        mul_one,Real.norm_eq_abs,abs_of_nonneg (r0 i)]
    rw [mem_closedBall,dist_comm]
    linarith [dist_triangle p (x i) (y i),dist_comm p (x i),r1 i,(bounds i).2,
      mul_lt_mul_of_pos_left (show b i < β by linarith) hC]
  obtain ⟨q,_,σ,k,ty⟩ := (isCompact_closedBall _ _).tendsto_subseq bounded
  have a := tx.comp k.tendsto_atTop
  have l := a.dist ty
  have mq := hk.1.mem_of_tendsto ty (Eventually.of_forall fun i => my (σ i))
  have pn := dist_pos.mp (hρ.trans_le (ge_of_tendsto l (Eventually.of_forall fun i => (bounds (σ i)).1)))
  have z : slack u c p q = 0 := by
    have d := (l.const_mul c).sub ((hs.continuous.continuousAt.tendsto.comp a).dist
      (hs.continuous.continuousAt.tendsto.comp ty))
    have j := le_of_tendsto_of_tendsto d (((t0.comp k.tendsto_atTop).const_mul (1/2+ξ)).mul l)
      (Eventually.of_forall fun i => (less (σ i)).le)
    rw [mul_zero,zero_mul] at j
    exact le_antisymm j (sub_nonneg.mpr (by simpa only [Real.coe_toNNReal _ (show 0 ≤ c by linarith)]
      using (hk.2.2.dist_le_mul p mp q mq)))
  have hit : (p,q) ∈ arcPairs u K c β e := by
    refine ⟨⟨pc,mp,mq,
      le_of_tendsto ((Xc.comp (jacSmooth hs)).continuousAt.tendsto.comp tx)
        (Eventually.of_forall bound),pn,z⟩,?_⟩
    exact isClosed_closedBall.mem_of_tendsto ((l.inv₀ (dist_pos.mpr pn).ne').smul (a.sub ty))
      (Eventually.of_forall fun i => arc (σ i))
  have j := (half_pos hb).trans_le (sliceLower hc hb hit)
  have g := (mul_le_mul_of_nonneg_left (sliceMax hs ha hp hc hk hb hit).1
    (by linarith : 0 ≤ 1/2+ξ)).trans_lt budget
  rw [← mul_div_assoc,← slackSlope hs hc pn z] at g
  rw [← slackSlope hs hc pn z] at j
  obtain ⟨δ,d,m⟩ := far3aRay hs (by linarith) hk mp pn z he j hR g
  obtain ⟨i,u₀,v₀⟩ := (((tr.comp k.tendsto_atTop).eventually (gt_mem_nhds d)).and
    (ty.eventually (ball_mem_nhds _ d))).exists
  exact (m _ (r0 _) u₀ _ (my _) v₀ _ (h _).2.1 (less _)).not_ge (ge _)

#print axioms sharpGlobal



