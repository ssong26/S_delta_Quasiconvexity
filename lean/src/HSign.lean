import HChord
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
theorem lineIso (a : CrossCode) : Isometry (lineAt a) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,Real.dist_eq]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [nsq,sq_abs]
  unfold lineAt
  split <;> simp [pair]

theorem imageAxisLip {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}
    (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    ∃ k : NNReal, LipschitzOnWith k (imageAxis u K c i) (lineS u K c i) := by
  let r := margin (codeAt i) / 2
  have h : 0 < margin (codeAt i) := by unfold margin;positivity
  refine ⟨_,imageDirection hc (half_pos h) hv (lineIso (codeAt i)).lipschitzWith.lipschitzOnWith
    (axisLip hu hp hk hv hc eq i) ?_⟩
  intro w m
  obtain ⟨a,_,b,d⟩ := scaleBounds (endsClean m.1.1.1).1.1
  have k := le_mul_of_one_le_right h.le a
  apply valueOnStrip hv hc eq (x := pair w r) (i := i)
  refine ⟨m,?_,?_⟩
  · change -dist (lineAt (codeAt i) w) (endsAt u K c i w).1 < margin (codeAt i)/2
    unfold endsAt
    linarith
  · change margin (codeAt i)/2 < dist (lineAt (codeAt i) w) (endsAt u K c i w).2
    unfold endsAt
    linarith
theorem slopeNoZero {x y : ℝ} {t l : ℝ → Plane} {s δ : ℝ}
    (n : x ≠ y) (un : ‖t y‖ = 1)
    (small : dist (l y) (l x) + |s| * dist (t y) (t x) < δ)
    (dis : ∀ a : ℝ, |a-s| < δ → l x + s • t x ≠ l y + a • t y) :
    areaSign 0 (t y) (slope l x y + s • slope t x y) ≠ 0 := by
  intro z
  have ne : (0:Plane) ≠ t y := by intro e;rw [← e,norm_zero] at un;norm_num at un
  obtain ⟨k,h⟩ := scalarLine ne z
  rw [zero_add,sub_zero,slope_def_module,slope_def_module] at h
  have f := congrArg (fun p : Plane => (y-x) • p) h
  rw [smul_add,smul_inv_smul₀ (sub_ne_zero.mpr n.symm),smul_comm (y-x) s,
    smul_inv_smul₀ (sub_ne_zero.mpr n.symm),
    smul_smul] at f
  have b : l y + s • t y - (l x + s • t x) = ((y-x)*k) • t y := by
    rw [← f,smul_sub];abel
  have a : |(y-x)*k| < δ := by
    have j := dist_add_add_le (l y) (s • t y) (l x) (s • t x)
    rw [dist_smul₀,Real.norm_eq_abs,dist_eq_norm,b,norm_smul,un,mul_one,Real.norm_eq_abs] at j
    exact j.trans_lt small
  apply dis (s-(y-x)*k) (by rwa [sub_right_comm,sub_self,zero_sub,abs_neg])
  rw [sub_smul,← b];abel
#print axioms lineIso
#print axioms imageAxisLip
#print axioms slopeNoZero



theorem signLimit {l t : ℝ → Plane} {x r δ : ℝ} {L T : Plane} {S : Set ℝ}
    (hd : 0 < δ) (acc : NeBot (𝓝[S \ {x}] x))
    (dl : HasDerivWithinAt l L S x) (dt : HasDerivWithinAt t T S x)
    (un : ∀ y ∈ S, ‖t y‖ = 1)
    (dis : ∀ y ∈ S, x ≠ y → ∀ s ∈ uIcc (0:ℝ) r, ∀ a : ℝ, |a-s| < δ →
      l x + s • t x ≠ l y + a • t y) :
    0 ≤ areaSign 0 (t x) L * areaSign 0 (t x) (L + r • T) := by
  let F := 𝓝[S \ {x}] x
  have cl : Tendsto l F (𝓝 (l x)) := dl.continuousWithinAt.mono sdiff_subset
  have ct : Tendsto t F (𝓝 (t x)) := dt.continuousWithinAt.mono sdiff_subset
  have sl := hasDerivWithinAt_iff_tendsto_slope.mp dl
  have st := hasDerivWithinAt_iff_tendsto_slope.mp dt
  have ca : Continuous (fun z : Plane × Plane => areaSign 0 z.1 z.2) := by
    unfold areaSign;fun_prop
  have b := ca.continuousAt.tendsto.comp (ct.prodMk_nhds sl)
  have d := ca.continuousAt.tendsto.comp (ct.prodMk_nhds (sl.add (st.const_smul r)))
  apply ge_of_tendsto (b.mul d)
  have sm : Tendsto (fun y => dist (l y) (l x) + |r| * dist (t y) (t x)) F (𝓝 0) := by
    simpa using (cl.dist (tendsto_const_nhds (x := l x))).add ((ct.dist (tendsto_const_nhds (x := t x))).const_mul |r|)
  filter_upwards [sm.eventually (gt_mem_nhds hd),self_mem_nhdsWithin] with y h m
  let g := fun s : ℝ => areaSign 0 (t y) (slope l x y + s • slope t x y)
  have j : ∀ s ∈ uIcc (0:ℝ) r, g s ≠ 0 := by
    intro s a
    apply slopeNoZero (show x ≠ y from fun e => m.2 e.symm) (un y m.1) _ (dis y m.1 (fun e => m.2 e.symm) s a)
    have k : |s| ≤ |r| := by
      rcases mem_uIcc.mp a with a|a
      · rw [abs_of_nonneg a.1,abs_of_nonneg (a.1.trans a.2)];exact a.2
      · rw [abs_of_nonpos a.2,abs_of_nonpos (a.1.trans a.2)];exact neg_le_neg a.1
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right k dist_nonneg)) h
  have a : 0 ≤ g 0 * g r := by
    by_contra! z
    have v : (0:ℝ) ∈ uIcc (g 0) (g r) := by
      rcases mul_neg_iff.mp z with m|m
      · exact mem_uIcc.mpr (.inr ⟨m.2.le,m.1.le⟩)
      · exact mem_uIcc.mpr (.inl ⟨m.1.le,m.2.le⟩)
    have cg : Continuous g := by unfold g areaSign;fun_prop
    obtain ⟨s,k,e⟩ := intermediate_value_uIcc cg.continuousOn v
    exact j s k e
  simpa only [g,zero_smul,add_zero,Function.comp_apply] using a
#print axioms signLimit

