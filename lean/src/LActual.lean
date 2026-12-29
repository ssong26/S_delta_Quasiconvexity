import LUniform
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
theorem debitCell (u : Plane → Plane) (c ε : ℝ) (H : Set Plane) :
    debit u c ε H = debit u c ε (H ∩ cell) := by
  unfold debit μ
  rw [Measure.restrict_restrict' cellMeas,Measure.restrict_restrict' cellMeas]
  simp [inter_comm, inter_left_comm,inter_assoc]

theorem actualPair {u : Plane → Plane} {K S : Set Plane} {γ c a R : ℝ}
    (hk : allowed u c K) (hc : 1 < c) (ha : 0 < a) (hR : 0 < R) :
    ∀ η > (0:ℝ), ∃ β₀ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ β ε : ℝ, β < β₀ → 0 < ε → ε < ε₀ →
    ∀ p ∈ K ∩ closedBall 0 R, ∀ q ∈ K ∩ closedBall 0 R, ∀ s ∈ S,
      dist p s ≤ β → a ≤ dist p q → slack u c p q < ε*dist p q → tilt u c p q ≤ γ →
      (s,p,q) ∈ thickPairs u K S c γ a R ∧ pairError u c (s,p,q) < η := by
  intro η hη
  refine ⟨η/2,by positivity,min (c-1) (η/(4*R)),lt_min (by linarith) (by positivity),?_⟩
  intro β ε hb he he' p mp q mq s ms d l h g
  have cp := one_pos.trans hc
  have n : 0 ≤ slack u c p q := sub_nonneg.mpr (by
    simpa only [Real.coe_toNNReal _ cp.le] using hk.2.2.dist_le_mul p mp.1 q mq.1)
  obtain ⟨e,w⟩ := lt_min_iff.mp he'
  have y : dist p q ≤ 2*R := by
    linarith [dist_triangle p 0 q,dist_comm q 0,mem_closedBall.mp mp.2,mem_closedBall.mp mq.2]
  have b : a ≤ dist (u p) (u q) := by
    unfold slack at h
    nlinarith
  refine ⟨⟨ms,mp,mq,l,b,g⟩,?_⟩
  change dist p s + |slack u c p q| < η
  rw [abs_of_nonneg n]
  nlinarith [(lt_div_iff₀ (by positivity : 0 < 4*R)).mp w]

theorem secondAbsorb {ξ ε L a E h : ℝ} (hx : 0 < ξ) (he : 0 < ε) (ha : 0 < a)
    (l : a ≤ L) (small : E ≤ ξ*ε*L + ε*(ξ*a/2))
    (low : (1+2*ξ)*ε*L - E ≤ h) : ε*L < h := by
  have j := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ ξ*ε)
  linarith [show 0 < ξ*ε*a by positivity]
#print axioms debitCell
#print axioms actualPair
#print axioms secondAbsorb
