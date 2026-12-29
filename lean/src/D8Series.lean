import D8Thin
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem debitSeries8 {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    (hs : ContDiff ℝ ∞ u) {c ε a D : ℝ} (hc : 0 < c) (he : 0 < ε)
    (ha : 0 < a) (hd : 0 ≤ D) {K : Set Plane} (hk : IsClosed K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (P : ℕ → Set Plane) (gap : ∀ i, ∀ x ∈ P i, gap8 u c x ≤ dy8 i)
    (cost : ∀ i, ∀ H ⊆ P i, debit u c ε H ≤ D*(dy8 i)^a)
    (j : ℕ) {S : Set Plane} (sub : S ⊆ K ∩ cell)
    (cov : ∀ p ∈ S, ∃ i ≥ j, p ∈ P i) :
    debit u c ε S ≤ D/(1-(1/2:ℝ)^a)*(dy8 j)^a := by
  let q := (1/2:ℝ)^a
  have lt : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  let W := D/(1-q)
  have wp : 0 ≤ W := div_nonneg hd (by linarith)
  let T := fun n : ℕ => volume.real cell*(2*c*dy8 n)/ε
  have bound (n i : ℕ) (H : Set Plane) (b : H ⊆ K ∩ cell)
      (h : ∀ p ∈ H, ∃ t ≥ i, p ∈ P t) :
      debit u c ε H ≤ W*(dy8 i)^a + T (i+n) := by
    induction n generalizing i H with
    | zero =>
      have u₁ : H ⊆ cell := b.trans inter_subset_right
      have r : 0 < dy8 i := by unfold dy8;positivity
      have g : ∀ p ∈ H, gap8 u c p ≤ dy8 i := by
        intro p m
        obtain ⟨t,l,y⟩ := h p m
        exact (gap t p y).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) l)
      refine (layer8 hu hs hc le_rfl he r.le u₁ (fun p m => reg _ (b m).1) g).trans ?_
      rw [Nat.add_zero]
      exact le_add_of_nonneg_of_le (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (measureReal_mono u₁ compactCell.measure_lt_top.ne)
          (by positivity)) he.le)
    | succ n ih =>
      have v := ih (i+1) (H \ P i) (sdiff_subset.trans b) (by
        intro p m
        obtain ⟨t,l,y⟩ := h p m.1
        exact ⟨t,lt_of_le_of_ne l (by rintro rfl;exact m.2 y),y⟩)
      refine (debitCut hu hk reg he (b.trans inter_subset_left) (P i)).trans
        ((add_le_add (cost i _ inter_subset_right) v).trans ?_)
      rw [show i+1+n = i+n.succ by omega,show dy8 (i+1) = dy8 i*(1/2) by unfold dy8;rw [pow_succ],
        Real.mul_rpow (by unfold dy8;positivity) (by norm_num)]
      have eq : W*(1-q) = D := div_mul_cancel₀ _ (by linarith)
      change D*(dy8 i)^a+(W*((dy8 i)^a*q)+_) ≤ _
      linarith only [congrArg (fun z => z*(dy8 i)^a) eq]
  have z : Tendsto (fun n : ℕ => T (j+n)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    unfold T dy8
    simp only [pow_add]
    simpa using (((h.const_mul ((1/2:ℝ)^j)).const_mul (2*c)).const_mul
      (volume.real cell)).div_const ε
  have v := ge_of_tendsto (z.const_add (W*(dy8 j)^a))
    (Eventually.of_forall fun n => bound n j S sub cov)
  simpa [W,q] using v
#print axioms debitSeries8
