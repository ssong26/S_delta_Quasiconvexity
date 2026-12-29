import TAway
open Set MeasureTheory Filter Topology Metric
noncomputable section
namespace Morrey
def edge (K : Set Plane) (e : Plane) (r s : ℝ) :=
  {p | ∀ t ∈ Icc s r, p+t • e ∉ K}
def copies (S : Set Plane) (e : Plane) (r s : ℝ) :=
  ⋃ i ∈ Finset.range (⌊r/s⌋₊+1), (fun p => p+((i:ℝ)*s) • e) ⁻¹' S
theorem edgeMeas {K S : Set Plane} (hk : IsClosed K) (hs : MeasurableSet S)
    (sub : S ⊆ cell) (e : Plane) (r s : ℝ) : MeasurableSet (S ∩ edge K e r s) := by
  let f := fun z : Plane × ℝ => z.1 + z.2 • e
  let W := (cell ×ˢ Icc s r) ∩ f ⁻¹' K
  have h : IsCompact W := (compactCell.prod isCompact_Icc).inter_right
    (hk.preimage (by unfold f;fun_prop))
  have a : S ∩ edge K e r s = S \ Prod.fst '' W := by
    ext p
    constructor
    · rintro ⟨m,g⟩
      refine ⟨m,?_⟩
      rintro ⟨⟨p,t⟩,⟨⟨_,l⟩,b⟩,rfl⟩
      exact g t l b
    · rintro ⟨m,g⟩
      exact ⟨m,fun t l b => g ⟨(p,t),⟨⟨sub m,l⟩,b⟩,rfl⟩⟩
  rw [a]
  exact hs.diff (h.image continuous_fst).measurableSet
theorem copiesBound {S K : Set Plane} (m : MeasurableSet S)
    {e : Plane} (he : ‖e‖ = 1) {r s M : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hM : cell ⊆ closedBall (0 : Plane) M) (subS : S ⊆ clearStrip K e r s) :
    copies S e r s ⊆ closedBall (0 : Plane) (M+r) ∧
    r/s * volume.real S ≤ volume.real (copies S e r s) := by
  let N := ⌊r/s⌋₊
  let I := Finset.range (N+1)
  let U := fun i : ℕ => (fun p => p + ((i:ℝ)*s) • e) ⁻¹' S
  have l (i : ℕ) (hi : i ∈ I) : (i:ℝ)*s ≤ r := by
    have a : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (le_div_iff₀ hs).mp ((Nat.cast_le.mpr a).trans (Nat.floor_le (by positivity)))
  have dis (i j : ℕ) (hj : j ∈ I) (h : i < j) : Disjoint (U i) (U j) := by
    apply disjoint_left.mpr
    intro x a b
    have w : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    have k := (subS a).2 (j-i)
    dsimp only at k
    rw [Nat.cast_sub h.le,sub_mul,sub_smul,show x + ((i:ℝ)*s) • e + (((j:ℝ)*s) • e - ((i:ℝ)*s) • e) = x + ((j:ℝ)*s) • e by abel] at k
    exact k (by nlinarith) (by nlinarith [l j hj]) (subS b).1.2
  have d : (I : Set ℕ).PairwiseDisjoint U := by
    intro i hi j hj ne
    rcases ne.lt_or_gt with h|h
    · exact dis i j hj h
    · exact (dis j i hi h).symm
  have sub : (⋃ i ∈ I, U i) ⊆ closedBall (0 : Plane) (M+r) := by
    intro x hx
    obtain ⟨i,hi,a⟩ := mem_iUnion₂.mp hx
    have b := mem_closedBall.mp (hM (subS a).1.1)
    have t := dist_triangle x (x+((i:ℝ)*s) • e) 0
    rw [dist_self_add_right,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at t
    exact mem_closedBall.mpr (by linarith [l i hi])
  have eq (i) : volume (U i) = volume S := measure_preimage_add_right _ _ _
  have fin : volume S ≠ ⊤ := (measure_mono (show S ⊆ cell from fun _ h => (subS h).1.1)).trans_lt
    compactCell.measure_lt_top |>.ne

  refine ⟨sub,?_⟩
  change _ ≤ volume.real (⋃ i ∈ I, U i)
  rw [measureReal_biUnion_finset d (fun i _ => m.preimage (measurable_id.add_const _))
    (fun i _ => (eq i).trans_ne fin)]
  simp only [measureReal_def,eq,Finset.sum_const,nsmul_eq_mul,I,Finset.card_range,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le ENNReal.toReal_nonneg

theorem copiesVanish {K : Set Plane} (hk : IsClosed K) {e : Plane} (he : ‖e‖ = 1)
    {r C : ℝ} (hr : 0 < r) (hc : 0 < C) (S : ℝ → Set Plane)
    (sub : ∀ ε, S ε ⊆ K) (gap : ∀ ε, S ε ⊆ edge K e r (C*ε))
    (away : ∀ p, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ S ε, C*ε < dist x p) (z : Plane) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), z ∉ copies (S ε) e r (C*ε) := by
  let V := Icc 0 r ∩ (fun t : ℝ => z+t • e) ⁻¹' K
  have v : IsCompact V := isCompact_Icc.inter_right (hk.preimage (by fun_prop))
  obtain ⟨a,b⟩ : ∃ a : ℝ, ∀ t ∈ V, t ≤ a ∧ a ∈ V := by
    by_cases m : V.Nonempty
    · obtain ⟨a,l,h⟩ := v.exists_isMaxOn m continuousOn_id
      exact ⟨a,fun t w => ⟨h w,l⟩⟩
    exact ⟨0,fun t w => (m ⟨t,w⟩).elim⟩
  filter_upwards [away (z+a • e),self_mem_nhdsWithin] with ε w h
  intro l
  obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp l
  let t := (i:ℝ)*(C*ε)
  have p := mul_pos hc (show 0 < ε from h)
  have l : t ≤ r := (le_div_iff₀ p).mp ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hi))).trans (Nat.floor_le (by positivity)))
  have nt : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) p.le
  have g : z+t • e ∈ S ε := m
  obtain ⟨le,mv⟩ := b t ⟨⟨nt,l⟩,sub ε g⟩
  have d := w _ g
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr le)] at d
  apply gap ε g (a-t) ⟨by linarith,by linarith [mv.1.2]⟩
  rw [add_assoc,← add_smul,add_sub_cancel]
  exact mv.2
#print axioms edgeMeas
#print axioms copiesBound
#print axioms copiesVanish
