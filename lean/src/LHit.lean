import LActual
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c γ a R : ℝ}
theorem hit (hs : ContDiff ℝ ∞ u) (hk : allowed u c K) (hc : 1 < c)
    (k : IsCompact S) (ha : 0 < a) (hR : 0 < R) {U : Set Plane} (op : IsOpen U)
    (sub : partnerSet u K (S ∩ K) c (-1) γ ∪ partnerSet u K (S ∩ K) c 1 γ ⊆ U) :
    ∃ β₀ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ β ε : ℝ, β < β₀ → 0 < ε → ε < ε₀ →
    ∀ p ∈ K ∩ closedBall 0 R, ∀ q ∈ K ∩ closedBall 0 R, ∀ s ∈ S,
      dist p s ≤ β → a ≤ dist p q → slack u c p q < ε*dist p q → tilt u c p q ≤ γ →
      ∀ σ : Plane, ∀ d C : ℝ, 0 ≤ d → dist p σ ≤ d → dist p s ≤ (C-1)*d →
      s ∈ U ∧ dist σ s ≤ C*d := by
  obtain ⟨b,hb,t⟩ := hitOpen hs hk.1 k ha R op sub
  obtain ⟨β,hβ,ε,hε,v⟩ := actualPair (γ := γ) (S := S) hk hc ha hR b hb
  refine ⟨β,hβ,ε,hε,?_⟩
  intro x y i j l p mp q mq s ms e f g h σ d C _ u₁ u₂
  obtain ⟨m,n⟩ := v x y i j l p mp q mq s ms e f g h
  exact ⟨t _ m n,by linarith [dist_triangle σ p s,dist_comm σ p]⟩

set_option maxHeartbeats 400000 in
theorem jointLengths (hs : ContDiff ℝ ∞ u) (hk : allowed u c K) (hc : 1 < c)
    (k : IsCompact S) (ha : 0 < a) (hR : 0 < R)
    {P : Set Plane} (kp : IsCompact P) (sub : S ⊆ P) {L : Plane → ℝ}
    (cl : ContinuousOn L P)
    (top : ∀ s ∈ S, ∀ q ∈ K, s ≠ q → slack u c s q = 0 →
       tilt u c s q ≤ γ → dist s q ≤ L s) :
    ∀ η > (0:ℝ), ∃ β₀ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ β ε : ℝ, β < β₀ → 0 < ε → ε < ε₀ →
    ∀ p ∈ K ∩ closedBall 0 R, ∀ q ∈ K ∩ closedBall 0 R, ∀ s ∈ S,
      dist p s ≤ β → a ≤ dist p q → slack u c p q < ε*dist p q → tilt u c p q ≤ γ →
      dist p q ≤ L s + η ∧ ∀ σ ∈ P, ∀ q₁, dist p σ ≤ β → dist σ q₁ = L σ →
        dist p q - η ≤ dist p q₁ := by
  intro η hη
  obtain ⟨δ,hδ,low⟩ := lengthLower kp cl η hη
  obtain ⟨b,hb,t⟩ := lengthBound hs hk.1 k ha R (cl.mono sub) top _ (lt_min hη hδ)
  obtain ⟨β,hβ,ε,hε,v⟩ := actualPair (γ := γ) (S := S) hk hc ha hR b hb
  refine ⟨min β (δ/2),by positivity,ε,hε,?_⟩
  intro x y i j l p mp q mq s ms e f g h
  obtain ⟨i₁,i₂⟩ := lt_min_iff.mp i
  obtain ⟨m,n⟩ := v x y i₁ j l p mp q mq s ms e f g h
  have w := t (s,p,q) m n
  change dist p q ≤ L s + min η δ at w
  refine ⟨by linarith only [w,min_le_left η δ],?_⟩
  intro σ mσ q₁ o eq
  exact low s (sub ms) σ mσ p q q₁ (by linarith only [e,o,i₂,dist_triangle s p σ,dist_comm p s])
    (by linarith only [o,i₂,hδ]) (by linarith only [w,min_le_right η δ]) eq
#print axioms hit
#print axioms jointLengths


