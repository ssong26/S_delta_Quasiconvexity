import LRay
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

theorem compactThreshold {E : Type*} [TopologicalSpace E] {S : Set E}
    (k : IsCompact S) {f : E → ℝ} (cf : ContinuousOn f S)
    (pos : ∀ z ∈ S, 0 < f z) : ∃ r > (0:ℝ), ∀ z ∈ S, r ≤ f z := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨z,m,b⟩ := k.exists_isMinOn h cf
  exact ⟨_,pos z m,fun _ w => b w⟩

def thickPairs (u : Plane → Plane) (K S : Set Plane) (c γ a R : ℝ) :=
  {z : Plane × Plane × Plane | z.1 ∈ S ∧ z.2.1 ∈ K ∩ closedBall 0 R ∧
    z.2.2 ∈ K ∩ closedBall 0 R ∧ a ≤ dist z.2.1 z.2.2 ∧
    a ≤ dist (u z.2.1) (u z.2.2) ∧ tilt u c z.2.1 z.2.2 ≤ γ}

variable {u : Plane → Plane} {K S : Set Plane} {c γ a R : ℝ}
theorem thickCompact (hs : ContDiff ℝ ∞ u) (hk : IsClosed K) (k : IsCompact S)
    (ha : 0 < a) : IsCompact (thickPairs u K S c γ a R) := by
  have b := (isCompact_closedBall (0:Plane) R).inter_left hk
  let T := {z : Plane × Plane × Plane | a ≤ dist z.2.1 z.2.2 ∧ a ≤ dist (u z.2.1) (u z.2.2)}
  have hu := hs.continuous
  have t : IsClosed T := by
    unfold T
    apply IsClosed.inter (s₁ := {z : Plane × Plane × Plane | a ≤ dist z.2.1 z.2.2}) (s₂ := {z : Plane × Plane × Plane | a ≤ dist (u z.2.1) (u z.2.2)})
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)

  have v : ContinuousOn (fun z : Plane × Plane × Plane => tilt u c z.2.1 z.2.2) T := by
    intro z m
    have n := (ha.trans_le m.1).ne'
    have w := (ha.trans_le m.2).ne'
    have j := hs.continuous_fderiv (by simp)
    apply ContinuousAt.continuousWithinAt
    unfold tilt rayDir; fun_prop
  have e : thickPairs u K S c γ a R =
      (S ×ˢ (K ∩ closedBall 0 R) ×ˢ (K ∩ closedBall 0 R)) ∩
      {z ∈ T | tilt u c z.2.1 z.2.2 ≤ γ} := by
    ext z
    simp only [thickPairs,T,mem_ofPred_eq,mem_inter_iff,mem_prod]
    tauto
  rw [e]
  exact (k.prod (b.prod b)).inter_right (t.isClosed_le v continuousOn_const)

def pairError (u : Plane → Plane) (c : ℝ) (z : Plane × Plane × Plane) :=
  dist z.2.1 z.1 + |slack u c z.2.1 z.2.2|

theorem pairLimit {z : Plane × Plane × Plane} (h : z ∈ thickPairs u K S c γ a R)
    (ha : 0 < a) (le : pairError u c z ≤ 0) :
    z.2.1 = z.1 ∧ z.1 ∈ K ∧ z.2.2 ∈ K ∧ z.1 ≠ z.2.2 ∧
    slack u c z.1 z.2.2 = 0 ∧ tilt u c z.1 z.2.2 ≤ γ := by
  unfold pairError at le
  have e := dist_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (slack u c z.2.1 z.2.2)]) dist_nonneg)
  rw [← e]
  exact ⟨rfl,h.2.1.1,h.2.2.1.1,dist_pos.mp (ha.trans_le h.2.2.2.1),
    abs_nonpos_iff.mp (by linarith [dist_nonneg (x := z.2.1) (y := z.1)]),h.2.2.2.2.2⟩
#print axioms compactThreshold
#print axioms thickCompact
#print axioms pairLimit


