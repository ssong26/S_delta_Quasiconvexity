import IWindow
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}

set_option maxHeartbeats 1000000 in
theorem noFoot (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (hξ' : ξ < 1/2)
    (L : ℝ) (j : Patch) {z : ℝ} (absent : z ∉ Prod.fst '' footGraph u K c β j) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ window u K c β ξ L ε j, crossCoord j.1 x ≠ z := by
  obtain ⟨D,hD,far⟩ := farMargin hs.continuous ha hp hc
  obtain ⟨ρ,hρ,loc⟩ := globalChord hs hp hb
  by_contra bad
  obtain ⟨b,t,h⟩ := exists_seq_forall_of_frequently ((not_eventually.mp bad).and_eventually
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (half_pos hb) (half_pos (sub_pos.mpr hc)))))))
  have a (i) : ∃ x ∈ window u K c β ξ L (b i) j, crossCoord j.1 x = z := by
    have f := (h i).1
    push Not at f
    exact f
  choose x m coord using a
  have bound (i) := (m i).1.2.1
  choose y my ne arc less using (fun i => (m i).1.2.2)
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

  let G := fun i => (x i + offset L (b i),x i-y i)
  have mem (i) : G i ∈ cell ×ˢ closedBall (0:Plane) D := by
    refine ⟨(m i).2.1,mem_closedBall.mpr ?_⟩
    rw [dist_zero_right,← dist_eq_norm]
    exact (bounds i).2
  obtain ⟨⟨p,d⟩,_,σ,k,tg⟩ := (compactCell.prod (isCompact_closedBall _ _)).tendsto_subseq mem
  let q := p-d
  have tx : Tendsto (x ∘ σ) atTop (𝓝 p) := by
    simpa [G,Function.comp_def] using tg.fst_nhds.sub ((offsetZero L).comp (t.comp k.tendsto_atTop))
  have ty : Tendsto (y ∘ σ) atTop (𝓝 q) := by
    simpa [G,Function.comp_def,q] using tx.sub tg.snd_nhds
  have l := tx.dist ty
  have mp := hk.1.mem_of_tendsto tx (Eventually.of_forall fun i => (m (σ i)).1.1)
  have mq := hk.1.mem_of_tendsto ty (Eventually.of_forall fun i => my (σ i))
  have pn := dist_pos.mp (hρ.trans_le (ge_of_tendsto l (Eventually.of_forall fun i => (bounds (σ i)).1)))
  have t0 := t.mono_right nhdsWithin_le_nhds
  have tight : slack u c p q = 0 := by
    have a := (l.const_mul c).sub ((hs.continuous.continuousAt.tendsto.comp tx).dist
      (hs.continuous.continuousAt.tendsto.comp ty))
    have w := le_of_tendsto_of_tendsto a (((t0.comp k.tendsto_atTop).const_mul (1/2+ξ)).mul l)
      (Eventually.of_forall fun i => (less (σ i)).le)
    rw [mul_zero,zero_mul] at w
    exact le_antisymm w (sub_nonneg.mpr (by simpa only [Real.coe_toNNReal _ (show 0 ≤ c by linarith)]
      using (hk.2.2.dist_le_mul p mp q mq)))
  have w : p ∈ cell ∩ (j.2 : Set Plane) :=
    (compactCell.isClosed.inter j.2.isCompact.isClosed).mem_of_tendsto tg.fst_nhds
      (Eventually.of_forall fun i => (m (σ i)).2)
  have hit : (p,q) ∈ arcPairs u K c β j.1 := by
    refine ⟨⟨w.1,mp,mq,le_of_tendsto ((Xc.comp (jacSmooth hs)).continuousAt.tendsto.comp tx)
        (Eventually.of_forall fun i => bound (σ i)),pn,tight⟩,?_⟩
    exact isClosed_closedBall.mem_of_tendsto ((l.inv₀ (dist_pos.mpr pn).ne').smul (tx.sub ty))
      (Eventually.of_forall fun i => arc (σ i))
  have f : Continuous (crossCoord j.1) := by unfold crossCoord;fun_prop
  have yz : crossCoord j.1 p = z := tendsto_nhds_unique (f.continuousAt.tendsto.comp tx)
    (tendsto_const_nhds.congr (fun i => (coord (σ i)).symm))
  exact absent ⟨_,⟨p,⟨⟨(p,q),hit,rfl⟩,w.2⟩,rfl⟩,yz⟩
#print axioms noFoot

