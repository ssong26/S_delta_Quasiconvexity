import D8Series
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem totalTang8 {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    (hs : ContDiff ℝ ∞ u) {c ε β γ a D Λ : ℝ} (hc : 0 < c) (he : 0 < ε)
    (ec : ε < c) (hg : 0 < γ) (ha : 0 < a) (hd : 0 ≤ D) {K : Set Plane}
    (hk : IsClosed K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (α : Plane → ℝ) (near : Plane → Plane) :
    let U := drop8 u c ε β K \ high8 u c ε β γ K
    (∀ i : ℕ, ∀ H ⊆ U,
      (∀ p ∈ H, ∃ q, (p,q) ∈ pairs8 u c ε β K ∧ tilt u c p q ∈ bin8 i ∧
        α (near p) ≤ Λ*Real.sqrt (dy8 i)) →
      debit u c ε H ≤ D*(dy8 i)^a) →
    ∀ H ⊆ U, H ⊆ tang8 u c ε β γ Λ K α near →
      debit u c ε H ≤ (D/(1-(1/2:ℝ)^a)*2^a)*γ^a := by
  classical
  intro U cost H sub t
  let P := fun i => {p ∈ U | ∃ q, (p,q) ∈ pairs8 u c ε β K ∧ tilt u c p q ∈ bin8 i ∧
        α (near p) ≤ Λ*Real.sqrt (dy8 i)}
  have ex : ∃ j : ℕ, dy8 j ≤ 2*γ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually
      (ge_mem_nhds (by positivity : 0 < 2*γ))).exists
  let j := Nat.find ex
  have h : dy8 j ≤ 2*γ := Nat.find_spec ex
  have cov : ∀ p ∈ H, ∃ i ≥ j, p ∈ P i := by
    intro p m
    obtain ⟨q,z,g,i,b,l⟩ := t m
    have w := b.1
    unfold dy8 at w
    rw [pow_succ] at w
    exact ⟨i,Nat.find_min' ex (show dy8 i ≤ 2*γ by unfold dy8;linarith),sub m,q,z,b,l⟩
  have gap : ∀ i, ∀ p ∈ P i, gap8 u c p ≤ dy8 i := by
    rintro i p ⟨_,q,z,b,_⟩
    exact (gapTilt8 ec (p,q) z).trans b.2
  refine (debitSeries8 hu hs hc he ha hd hk reg P gap
    (fun i S l => cost i S (fun _ m => (l m).1) (fun _ m => (l m).2)) j
    (fun _ m => ⟨(sub m).1.1.1.1,(sub m).1.2⟩) cov).trans ?_
  rw [mul_assoc,← Real.mul_rpow (by norm_num) hg.le]
  have v := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ha
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold dy8;positivity) h ha.le)
    (div_nonneg hd (by linarith))
#print axioms totalTang8
