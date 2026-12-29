import GDense
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
attribute [local irreducible] pert emb wave

theorem pickNorm {E : Type*} [NormedAddCommGroup E] {s : Set E} (d : Dense s) {e : ℝ} (h : 0 < e) : ∃ w ∈ s, ‖w‖ < e := by
  obtain ⟨w,a,b⟩ := d.exists_dist_lt 0 h
  exact ⟨w,a,by rwa [dist_zero_left] at b⟩

set_option maxRecDepth 10000 in
/-- the dense class of section 9 -/
theorem denseClass (A : Mat) (φ : Plane → Plane) (hp : Periodic2 φ) (hs : ContDiff ℝ ∞ φ) :
    ∃ (ψ : ℕ → Plane → Plane) (M : NNReal),
      (∀ n, (∃ E : Set ℝ, E.Countable ∧ ∀ c > 1, c ∉ E → goodLevel (deform A (ψ n)) c) ∧
        LipschitzWith M (ψ n) ∧ Periodic2 (ψ n) ∧ ContDiff ℝ ∞ (ψ n)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => jacobian (ψ n) x) atTop (𝓝 (jacobian φ x)) := by
  have g := (grdSmooth hs).continuous
  have per (w : Par) : Periodic2 (bend' φ w) := fun x n => by unfold bend';rw [hp,pertPer]
  obtain ⟨M,hM⟩ := ((compactCell.prod (isCompact_closedBall (0:Par) 1)).image g).isBounded.exists_norm_le
  have bd {w : Par} (hw : ‖w‖ ≤ 1) (x : Plane) : ‖fderiv ℝ (bend' φ w) x‖ ≤ M := by
    obtain ⟨n,hn⟩ := repCell x
    have e : fderiv ℝ (bend' φ w) x = fderiv ℝ (bend' φ w) (x+shift n) := by
      rw [← fderiv_comp_add_right]
      congr 1;funext y;exact (per w y n).symm
    rw [e]
    exact hM _ ⟨(x+shift n,w),⟨hn,by simpa using hw⟩,rfl⟩
  have de := Measure.dense_of_ae (genericGood (A := A) hs hp)
  have pick (n : ℕ) := pickNorm de (e := 1/((n:ℝ)+1)) Nat.one_div_pos_of_nat
  choose w hw dw using pick
  have small (n : ℕ) : ‖w n‖ ≤ 1/((n:ℝ)+1) := le_of_lt (dw n)
  have one (n : ℕ) : ‖w n‖ ≤ 1 := (small n).trans (by
    rw [div_le_one (by positivity)];have : (0:ℝ) ≤ n := n.cast_nonneg
    linarith)
  have lim : Tendsto w atTop (𝓝 0) := squeeze_zero_norm small tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => bend' φ (w n),M.toNNReal,fun n => ⟨hw n,?_,per _,bendSmooth hs _⟩,Eventually.of_forall fun x => ?_⟩
  · refine lipschitzWith_of_nnnorm_fderiv_le ((bendSmooth hs _).differentiable (by simp)) fun x => ?_
    rw [← NNReal.coe_le_coe,coe_nnnorm]
    exact (bd (one n) x).trans (Real.le_coe_toNNReal M)
  · have z : bend' φ 0 = φ := by funext x;unfold bend';rw [pertZero];exact add_zero _
    have c : Continuous (fun w : Par => jet 0 (grd φ (x,w))) :=
      (jetC 0).comp (g.comp (continuous_const.prodMk continuous_id))
    have := (c.tendsto 0).comp lim
    have e : jet 0 (grd φ (x,0)) = jacobian φ x := by unfold grd;dsimp only;rw [z,jacJet]
    rw [e] at this
    exact this.congr fun n => (jacJet _ _).symm

/-- **Main theorem.** For every `d > 0` the function `S d` is quasiconvex:
the integral inequality holds for every matrix and every periodic Lipschitz map. -/
theorem S_quasiconvex (d : ℝ) (hd : 0 < d) (A : Mat) (φ : Plane → Plane) {k : NNReal}
    (hl : LipschitzWith k φ) (hp : Periodic2 φ) : S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ :=
  countReduction d hd (fun A φ _ _ hp hs _ => denseClass A φ hp hs) A φ hl hp
#print axioms S_quasiconvex
