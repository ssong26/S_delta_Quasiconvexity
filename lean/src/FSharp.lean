import HFinal
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}

theorem slackSlope (hs : ContDiff ℝ 1 u) (hc : 1 < c) {p q : Plane}
    (n : p ≠ q) (h : slack u c p q = 0) (e : Facing) :
    alongSlack u c p q e.1 = sliceD u c e p q := by
  have l : u p ≠ u q := dist_pos.mp ((mul_pos (by linarith : 0 < c) (dist_pos.mpr n)).trans_eq
    (sub_eq_zero.mp h))
  have a : DifferentiableAt ℝ (fun x => dist x q) p :=
    differentiableAt_id.dist ℝ (differentiableAt_const q) n
  have b : DifferentiableAt ℝ (fun x => dist x (u q)) (u p) :=
    differentiableAt_id.dist ℝ (differentiableAt_const (u q)) l
  have d := a.hasFDerivAt
  have f := b.hasFDerivAt
  rw [distDerivative n] at d
  rw [distDerivative l] at f
  let g := fun z : Plane × Plane => slack u c z.1 z.2
  have j : DifferentiableAt ℝ g (p,q) := by
    have i : DifferentiableAt ℝ (Prod.fst : Plane × Plane → Plane) (p,q) := differentiableAt_fst
    have k : DifferentiableAt ℝ (Prod.snd : Plane × Plane → Plane) (p,q) := differentiableAt_snd
    exact (differentiableAt_const c |>.mul (i.dist ℝ k n)).sub
      (((hs.differentiable one_ne_zero _).comp _ i).dist ℝ
        ((hs.differentiable one_ne_zero _).comp _ k) l)
  have eq := (HasFDerivAt.comp (g := g) (f := fun x => (x,q)) p j.hasFDerivAt ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk
    (hasFDerivAt_const q p (𝕜 := ℝ)))).unique
      ((d.const_mul c).sub (f.comp p (hs.differentiable one_ne_zero p).hasFDerivAt))
  exact DFunLike.congr_fun eq (e.1 : Plane)

set_option maxHeartbeats 900000 in
theorem sharpSlice (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (hξ : 0 < ξ) (hξ' : ξ < 1/2)
    {p : Plane} (mp : p ∈ K) (e : Facing) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (budget : (1/2+ξ)*sliceW u K c β e p < R) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r : ℝ, 0 ≤ r → r ≤ C*ε →
      let x := p+r • (e.1 : Plane)
      x ∈ cell → X (jacobian u x) ≤ c-β → ∀ y ∈ K, x ≠ y →
      rayDir x y ∈ closedBall (e.1 : Plane) (min e.2 (β/(4*c))) →
      slack u c x y < (1/2+ξ)*ε*dist x y → r < R*ε := by
  obtain ⟨D,hD,far⟩ := farMargin hs.continuous ha hp hc
  obtain ⟨ρ,hρ,loc⟩ := uniformChord hs hb
  have he := mem_sphere_zero_iff_norm.mp e.1.property
  by_contra bad
  obtain ⟨b,t,h⟩ := exists_seq_forall_of_frequently ((not_eventually.mp bad).and_eventually
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (half_pos hb) (half_pos (sub_pos.mpr hc)))))))
  have w (n) := (h n).1
  dsimp only at w
  push Not at w
  choose r r0 r1 cellx bound y my ne arc less ge using w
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
      have f := loc (x i) (cellx i) c (bound i) (y i) (by rw [dist_comm];exact k.le)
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
    refine ⟨⟨compactCell.isClosed.mem_of_tendsto tx (Eventually.of_forall cellx),mp,mq,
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
#print axioms slackSlope
#print axioms sharpSlice


