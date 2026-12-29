import KBad
open MeasureTheory Set Filter Topology
noncomputable section
namespace Morrey
def depthCap (η ξ ε L ψ : ℝ) := Real.sqrt ((1+η)*(1+2*ξ)*ε*(L+η)/ψ)

theorem capCover {η ξ ε L ψ r h a : ℝ} (hp : 0 < ψ) (hr : 0 ≤ r)
    (he : 0 ≤ ε) (hx : 0 ≤ ξ) (hn : 0 ≤ η) (hl : a ≤ L+η)
    (low : ψ*r^2/2 ≤ (1+η)*h) (hi : h ≤ (1/2+ξ)*ε*a) :
    r ∈ Icc 0 (depthCap η ξ ε L ψ) := by
  refine ⟨hr, Real.le_sqrt_of_sq_le ((le_div_iff₀ hp).2 ?_)⟩
  have j : h ≤ (1/2+ξ)*ε*(L+η) := hi.trans (by gcongr)
  linarith [low.trans (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 1+η))]

theorem rayDebit {η ξ ε L ψ b α : ℝ} (hp : 0 < ψ) (he : 0 ≤ ε) (hx : 0 ≤ ξ)
    (hn : 0 ≤ η) (hl : 0 ≤ L) (hb : 0 ≤ b) (ha : 0 ≤ α)
    (g J : ℝ → ℝ)
    (hi : IntervalIntegrable (fun r => g r * J r) volume 0 (depthCap η ξ ε L ψ))
    (bd : ∀ r ∈ Icc 0 (depthCap η ξ ε L ψ),
      g r ≤ (1+η)*b*ψ*r ∧ 0 ≤ J r ∧ J r ≤ (1+η)*α) :
    (∫ r in (0:ℝ)..depthCap η ξ ε L ψ, g r * J r) ≤
      (1+η)^3*(1/2+ξ)*ε*(L+η)*b*α := by
  let M := (1+η)*b*ψ*((1+η)*α)
  have z : 0 ≤ depthCap η ξ ε L ψ := Real.sqrt_nonneg _
  have k : Continuous (fun r : ℝ => M*r) := by fun_prop
  refine (intervalIntegral.integral_mono_on z hi (k.intervalIntegrable _ _) ?_).trans ?_
  · intro r h
    obtain ⟨x,y,w⟩ := bd r h
    have p := h.1
    exact (mul_le_mul x w y (by positivity)).trans_eq (by unfold M; ring)
  · rw [intervalIntegral.integral_const_mul, integral_id]
    unfold M depthCap
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp; ring)

theorem rayLimit {ξ A B t : ℝ} (ht : 0 < t) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), (1+η)^3*(1/2+ξ)*(A+η*B) ≤ (1/2+ξ)*A+t := by
  have h : Continuous (fun η : ℝ => (1+η)^3*(1/2+ξ)*(A+η*B)) := by fun_prop
  exact ((h.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
    (gt_mem_nhds (by simp [ht] : (1+(0:ℝ))^3*(1/2+ξ)*(A+0*B) < (1/2+ξ)*A+t))).mono
      fun _ x => x.le
#print axioms capCover
#print axioms rayDebit
#print axioms rayLimit
