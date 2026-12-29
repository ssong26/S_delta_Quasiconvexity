import EBoundary
open Set MeasureTheory Metric
noncomputable section
namespace Morrey
def clearStrip (K : Set Plane) (e : Plane) (r s : ℝ) :=
  {p ∈ cell ∩ K | ∀ i : ℕ, s ≤ (i:ℝ)*s → (i:ℝ)*s ≤ r → p + ((i:ℝ)*s) • e ∉ K}

theorem stripPacking {K : Set Plane} (hk : IsClosed K) {e : Plane} (he : ‖e‖ = 1)
    {r s M : ℝ} (hr : 0 < r) (hs : 0 < s) (hM : cell ⊆ closedBall (0 : Plane) M) :
    volume.real (clearStrip K e r s) ≤ volume.real (closedBall (0 : Plane) (M+r)) / r * s := by
  let S := clearStrip K e r s
  let N := ⌊r/s⌋₊
  let I := Finset.range (N+1)
  let U := fun i : ℕ => (fun p => p + ((i:ℝ)*s) • e) ⁻¹' S
  have m : MeasurableSet S := by
    change MeasurableSet ((cell ∩ K) ∩ {p | ∀ i : ℕ, s ≤ (i:ℝ)*s → (i:ℝ)*s ≤ r → p + ((i:ℝ)*s) • e ∉ K})
    simp only [ofPred_forall]
    exact (compactCell.measurableSet.inter hk.measurableSet).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        hk.measurableSet.compl.preimage (measurable_id.add_const _))
  have l (i : ℕ) (hi : i ∈ I) : (i:ℝ)*s ≤ r := by
    have a : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (le_div_iff₀ hs).mp ((Nat.cast_le.mpr a).trans (Nat.floor_le (by positivity)))
  have dis (i j : ℕ) (hj : j ∈ I) (h : i < j) : Disjoint (U i) (U j) := by
    apply disjoint_left.mpr
    intro x a b
    have w : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    have k := a.2 (j-i)
    dsimp only at k
    rw [Nat.cast_sub h.le,sub_mul,sub_smul,show x + ((i:ℝ)*s) • e + (((j:ℝ)*s) • e - ((i:ℝ)*s) • e) = x + ((j:ℝ)*s) • e by abel] at k
    exact k (by nlinarith) (by nlinarith [l j hj]) b.1.2
  have d : (I : Set ℕ).PairwiseDisjoint U := by
    intro i hi j hj ne
    rcases ne.lt_or_gt with h|h
    · exact dis i j hj h
    · exact (dis j i hi h).symm
  have sub : (⋃ i ∈ I, U i) ⊆ closedBall (0 : Plane) (M+r) := by
    intro x hx
    obtain ⟨i,hi,a⟩ := mem_iUnion₂.mp hx
    have b := mem_closedBall.mp (hM a.1.1)
    have t := dist_triangle x (x+((i:ℝ)*s) • e) 0
    rw [dist_self_add_right,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at t
    exact mem_closedBall.mpr (by linarith [l i hi])
  have eq (i) : volume (U i) = volume S := measure_preimage_add_right _ _ _
  have fin : volume S ≠ ⊤ := (measure_mono (show S ⊆ cell from fun _ h => h.1.1)).trans_lt
    compactCell.measure_lt_top |>.ne
  have b := measureReal_mono (μ := volume) sub (isCompact_closedBall _ _).measure_lt_top.ne
  rw [measureReal_biUnion_finset d (fun i _ => m.preimage (measurable_id.add_const _))
    (fun i _ => (eq i).trans_ne fin)] at b
  simp only [measureReal_def,eq,Finset.sum_const, nsmul_eq_mul,I,Finset.card_range,Nat.cast_add,
    Nat.cast_one] at b
  have f : r/s ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have g : r/s * volume.real S ≤ volume.real (closedBall (0 : Plane) (M+r)) :=
    (mul_le_mul_of_nonneg_right f measureReal_nonneg).trans b
  rw [div_mul_eq_mul_div] at g ⊢
  exact (le_div_iff₀ hr).mpr (by rw [mul_comm];exact (div_le_iff₀ hs).mp g)
#print axioms stripPacking

