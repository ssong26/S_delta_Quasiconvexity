import TSecond
open MeasureTheory Set Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c ξ β : ℝ}

theorem far3dPoint {L d κ U y J J' W : ℝ} (F : Mat)
    (h : tangentCost c F = κ*U*(y+c)) (k : 0 < κ)
    (w : W = L/κ) (j : U*d = J) (a : y*J = J') :
    W*tangentCost c F*d = L*(c*J+J') := by
  rw [w,h,← a,← j]
  field_simp
  ring

theorem near4c {P : Set Plane} (h : ∀ x ∈ P, ∃ d ψ a b H : ℝ,
    0 < d ∧ 0 < ψ ∧ a ≤ ψ/8 ∧ b*d ≤ ψ/8 ∧ 0 ≤ H ∧
    H ≤ -ψ*d^2/2 + a*d^2 + b*d^3) : P = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p m
  obtain ⟨d,ψ,a,b,H,l,r,s,t,z,w⟩ := h p m
  linarith [mul_le_mul_of_nonneg_right s (sq_nonneg d),
    mul_le_mul_of_nonneg_right t (sq_nonneg d),mul_pos r (pow_pos l 2)]

theorem near4d {ε L ψ d y α : ℝ} (hc : 0 ≤ y+c) (ha : 0 ≤ α)
    {r : ℝ} (depth : ψ*d^2/2 ≤ (1+r)*(1/2+ξ)*ε*L) :
    (y+c)*α*(ψ*d^2/2) ≤ (1+r)*(1/2+ξ)*ε*L*(y+c)*α := by
  linarith [mul_le_mul_of_nonneg_left depth (mul_nonneg hc ha)]

theorem near4e (hξ : 0 < ξ) (P : ℝ → Set Plane)
    (h : ∃ L₀ ν γ C : ℝ, ∃ err : ℝ → ℝ,
      0 < L₀ ∧ C*ν < ξ*L₀^2/2 ∧ C*Real.sqrt γ < ξ*L₀/2 ∧
      Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ P ε, ∃ q ∈ cutA u K c ξ ε,
        L₀ ≤ dist x q ∧
        slack u c x q < ε*dist x q ∧
        (1+2*ξ)*ε*dist x q-C*(ν/L₀^2+Real.sqrt γ/L₀)*ε*dist x q-ε*err ε ≤
          slack u c x q) : ∀ᶠ ε in 𝓝[>] (0:ℝ), P ε = ∅ := by
  obtain ⟨l,v,g,C,e,hl,hn,hg,he,a⟩ := h
  filter_upwards [a,nearSecond hl hn hg he hξ] with ε b d
  apply eq_empty_of_forall_notMem
  intro x m
  obtain ⟨q,_,l',s,t⟩ := b x m
  exact (s.trans_le (d _ l').le).not_ge t

#print axioms far3dPoint
#print axioms near4c
#print axioms near4d
#print axioms near4e

