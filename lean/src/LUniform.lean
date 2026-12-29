import LPair
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c γ a R : ℝ}
theorem lengthBound (hs : ContDiff ℝ ∞ u) (hk : IsClosed K) (k : IsCompact S)
    (ha : 0 < a) (R : ℝ) {L : Plane → ℝ} (cl : ContinuousOn L S)
    (top : ∀ s ∈ S, ∀ q ∈ K, s ≠ q → slack u c s q = 0 →
       tilt u c s q ≤ γ → dist s q ≤ L s) :
    ∀ η > (0:ℝ), ∃ b > (0:ℝ), ∀ z ∈ thickPairs u K S c γ a R,
      pairError u c z < b → dist z.2.1 z.2.2 ≤ L z.1 + η := by
  intro η hη
  have t := thickCompact (c := c) (γ := γ) (R := R) hs hk k ha
  have l : ContinuousOn (fun z : Plane × Plane × Plane => L z.1 + η)
      (thickPairs u K S c γ a R) :=
    (cl.comp continuous_fst.continuousOn (show MapsTo Prod.fst (thickPairs u K S c γ a R) S from fun _ h => h.1)).add continuousOn_const
  have f : Continuous (pairError u c) := by
    have hu := hs.continuous
    unfold pairError slack; fun_prop
  have d : Continuous (fun z : Plane × Plane × Plane => dist z.2.1 z.2.2) := by fun_prop
  have v := t.of_isClosed_subset (t.isClosed.isClosed_le l d.continuousOn) (fun _ h => h.1)
  obtain ⟨b,hb,bound⟩ := compactThreshold v f.continuousOn (by
    rintro z ⟨m,w⟩
    by_contra! h
    obtain ⟨e,_,q,n,g,y⟩ := pairLimit m ha h
    rw [e] at w
    linarith [top _ m.1 _ q n g y])
  exact ⟨b,hb,fun z m h => le_of_not_gt fun w => h.not_ge (bound z ⟨m,w.le⟩)⟩

theorem lengthLower {P : Set Plane} (k : IsCompact P) {L : Plane → ℝ} (cl : ContinuousOn L P) :
    ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ s ∈ P, ∀ σ ∈ P, ∀ p q q₁ : Plane,
      dist s σ < δ → dist p σ < δ → dist p q ≤ L s + δ →
      dist σ q₁ = L σ → dist p q - η ≤ dist p q₁ := by
  intro η he
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous cl) (η/3) (by positivity)
  refine ⟨min r (η/3),by positivity,?_⟩
  intro s ms σ mσ p q q₁ x y w e
  have a := h s ms σ mσ (lt_min_iff.mp x).1
  rw [Real.dist_eq] at a
  linarith [(abs_lt.mp a).2,dist_triangle σ p q₁,dist_comm p σ,min_le_right r (η/3)]

theorem hitOpen (hs : ContDiff ℝ ∞ u) (hk : IsClosed K) (k : IsCompact S)
    (ha : 0 < a) (R : ℝ) {U : Set Plane} (op : IsOpen U)
    (sub : partnerSet u K (S ∩ K) c (-1) γ ∪ partnerSet u K (S ∩ K) c 1 γ ⊆ U) :
    ∃ b > (0:ℝ), ∀ z ∈ thickPairs u K S c γ a R, pairError u c z < b → z.1 ∈ U := by
  have t := thickCompact (c := c) (γ := γ) (R := R) hs hk k ha
  have f : Continuous (pairError u c) := by
    have hu := hs.continuous
    unfold pairError slack; fun_prop
  obtain ⟨b,hb,w⟩ := compactThreshold (t.inter_right (op.isClosed_compl.preimage continuous_fst))
    f.continuousOn (by
      rintro z ⟨m,out⟩
      by_contra! le
      obtain ⟨_,p,q,n,g,y⟩ := pairLimit m ha le
      apply out
      apply sub
      rcases le_total (levelDir u z.1 z.2.2) 0 with h|h
      · exact Or.inl ⟨(z.1,z.2.2),⟨⟨m.1,p⟩,q,n,g,by simp [h],y⟩,rfl⟩
      · exact Or.inr ⟨(z.1,z.2.2),⟨⟨m.1,p⟩,q,n,g,by simp [h],y⟩,rfl⟩)
  exact ⟨b,hb,fun z m h => by_contra fun j => h.not_ge (w z ⟨m,j⟩)⟩
#print axioms lengthBound
#print axioms lengthLower
#print axioms hitOpen

