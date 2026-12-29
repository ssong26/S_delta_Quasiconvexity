import D
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey

theorem Gcont (d : ℝ) : Continuous (Gd d) := by
  have e : Gd d = fun A => ellD d A + max 0 (d-(X A-1))*max 0 (d-(1-Y A)) := by
    ext A
    unfold Gd G ellD
    have h := id2 d (X A) (Y A)
    by_cases hp : X A-1 ≤ d
    · rw [max_eq_right (sub_nonneg.mpr hp)]
      by_cases hq : 1-Y A ≤ d
      · rw [max_eq_right (sub_nonneg.mpr hq),ite_eq_left ⟨hp,hq⟩];linarith
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hq)),ite_eq_right (by tauto),mul_zero,add_zero]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hp)),ite_eq_right (by tauto),zero_mul,add_zero]
  rw [e]
  exact (ellC d).add ((continuous_const.max (continuous_const.sub (Xc.sub continuous_const))).mul
    (continuous_const.max (continuous_const.sub (continuous_const.sub Yc))))

theorem Scont {d : ℝ} (hd : 0 < d) : Continuous (S d) := by
  apply Continuous.if_le (continuous_const.max (ellC d)) (Gcont d) Xc continuous_const
  intro A e
  change X A = 1 at e
  have h := (lemma2 d _ _ hd (YleX A)).2.2.1 e.ge
  rw [s,ite_eq_left e.le] at h
  exact h

theorem energyLimit (d : ℝ) (hd : 0 < d) (A : Mat) (φ : Plane → Plane)
    (B : ℕ → Mat) (ψ : ℕ → Plane → Plane) {M : NNReal}
    (ha : Tendsto B atTop (𝓝 A)) (hl : ∀ n, LipschitzWith M (ψ n))
    (hj : ∀ᵐ x ∂μ, Tendsto (fun n => jacobian (ψ n) x) atTop (𝓝 (jacobian φ x))) :
    Tendsto (fun n => ∫ x, S d (B n + jacobian (ψ n) x) ∂μ) atTop
      (𝓝 (∫ x, S d (A + jacobian φ x) ∂μ)) := by
  let F := fun z : Mat × Op => S d (z.1 + jet 0 z.2)
  have cf : Continuous F := (Scont hd).comp (continuous_fst.add ((jetC 0).comp continuous_snd))
  obtain ⟨C,hC⟩ := (ha.isCompact_insert_range.prod (isCompact_closedBall (0 : Op) (M:ℝ))).exists_bound_of_continuousOn cf.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · exact fun n => (SI d (B n) (hl n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with x
    have h := hC (B n,fderiv ℝ (ψ n) x) ⟨Or.inr (mem_range_self n),
      Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact norm_fderiv_le_of_lipschitz ℝ (hl n))⟩
    simpa only [F,jet,zero_add,jacobian] using h
  · filter_upwards [hj] with x h
    exact (Scont hd).continuousAt.tendsto.comp (ha.add h)

theorem limitNonneg (d : ℝ) (hd : 0 < d) (A : Mat) (φ : Plane → Plane)
    (B : ℕ → Mat) (ψ : ℕ → Plane → Plane) {M : NNReal}
    (ha : Tendsto B atTop (𝓝 A)) (hl : ∀ n, LipschitzWith M (ψ n))
    (hj : ∀ᵐ x ∂μ, Tendsto (fun n => jacobian (ψ n) x) atTop (𝓝 (jacobian φ x)))
    (hn : ∀ n, 0 ≤ ∫ x, S d (B n + jacobian (ψ n) x) ∂μ) :
    0 ≤ ∫ x, S d (A + jacobian φ x) ∂μ :=
  ge_of_tendsto (energyLimit d hd A φ B ψ ha hl hj) (Eventually.of_forall hn)
#print axioms Gcont
#print axioms Scont
#print axioms energyLimit
#print axioms limitNonneg

