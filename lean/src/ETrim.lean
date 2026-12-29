import E13
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey
def trimK (u : Plane → Plane) (K : Set Plane) (b : ℝ) :=
  {p ∈ K | ∀ q ∈ K, dist (u p) (u q) ≤ b * dist p q}
def released (u : Plane → Plane) (K : Set Plane) (c ε : ℝ) := K \ trimK u K (c-ε)
variable {u : Plane → Plane} {K : Set Plane} {A : Mat} {c : ℝ}
theorem trimAllowed (hu : Continuous u) (hp : AffPer A u)
    (hk : IsClosed K) (hper : PerSet K) (b : ℝ) : allowed u b (trimK u K b) := by
  refine ⟨hk.inter (s₂ := {p | ∀ q ∈ K, dist (u p) (u q) ≤ b * dist p q}) ?_,?_,LipschitzOnWith.of_dist_le_mul ?_⟩
  · simp only [ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le (hu.dist continuous_const) (continuous_const.mul (continuous_id.dist continuous_const))
  · intro x hx n
    refine ⟨hper x hx.1 n,fun q hq => ?_⟩
    have e : q + shift (-n) + shift n = q := by ext i;simp [shift]
    have h := hx.2 _ (hper q hq (-n))
    conv => lhs;rhs;rw [← e]
    conv => rhs;rhs;rhs;rw [← e]
    rw [hp,hp,dist_add_right,dist_add_right]
    exact h
  · intro p h q l
    exact (h.2 q l.1).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal b) dist_nonneg)
theorem releaseIff (p : Plane) (ε : ℝ) :
    p ∈ released u K c ε ↔ p ∈ K ∧ ∃ q ∈ K, q ≠ p ∧
      c * dist p q - dist (u p) (u q) < ε * dist p q := by
  simp only [released,trimK,Set.mem_sdiff,mem_ofPred_eq]
  constructor
  · rintro ⟨h,l⟩
    have bad : ¬ ∀ q ∈ K, dist (u p) (u q) ≤ (c-ε)*dist p q := fun a => l ⟨h,a⟩
    push Not at bad
    obtain ⟨q,hq,s⟩ := bad
    exact ⟨h,q,hq,by rintro rfl;simp at s,by linarith⟩
  · rintro ⟨h,q,hq,_,s⟩
    exact ⟨h,fun a => by linarith [a.2 q hq]⟩
#print axioms trimAllowed
#print axioms releaseIff



