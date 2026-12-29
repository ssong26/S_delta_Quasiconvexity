import TGainArea
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey

theorem supportUpper (u : Plane → Plane) (c : ℝ) (p q x : Plane) :
    slack u c x q ≤ supportH u c p q x := by
  unfold slack supportH
  apply sub_le_sub_left
  rw [dist_eq_norm]
  apply (real_inner_le_norm _ _).trans
  by_cases h : u p = u q
  · simp [rayDir,h]
  rw [rayUnit h,one_mul]

theorem outwardTaylor {d ψ a b : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (smooth : ContDiffOn ℝ 3 f (Icc 0 d)) (zero : f 0 = 0)
    (first : iteratedDerivWithin 1 f (Icc 0 d) 0 = 0)
    (second : iteratedDerivWithin 2 f (Icc 0 d) 0 ≤ -ψ + 2*a)
    (third : ∀ r ∈ Icc 0 d, ‖iteratedDerivWithin 3 f (Icc 0 d) r‖ ≤ 2*b) :
    f d ≤ -ψ*d^2/2 + a*d^2 + b*d^3 := by
  have h := taylor_mean_remainder_bound (n := 2) smooth (right_mem_Icc.mpr hd.le) third
  rw [Real.norm_eq_abs] at h
  have k := (le_abs_self _).trans h
  rw [taylorWithinEval_succ,taylorWithinEval_succ] at k
  norm_num [zero,first, Nat.factorial,smul_eq_mul] at k
  linarith [mul_le_mul_of_nonneg_right second (sq_nonneg d)]

theorem angleCollapse {θ φ c y g C L : ℝ} (hc : 0 < c) (hl : 0 < L)
    (h : |φ| ≤ |θ|) (gap : |y| ≤ c-g)
    (small : c*|θ|^2/6 + 2*C*|θ|/L < g)
    (nn : 0 ≤ C)
    (tan : |c*Real.sin θ-y*Real.sin φ| ≤ C*(θ^2+φ^2)/L) : θ = 0 ∧ φ = 0 := by
  have z : |θ| ≤ 0 := by
    by_contra! t
    have a := abs_add_le (θ-Real.sin θ) (Real.sin θ)
    rw [sub_add_cancel] at a
    have b := abs_add_le (c*Real.sin θ-y*Real.sin φ) (y*Real.sin φ)
    rw [sub_add_cancel,abs_mul,abs_of_pos hc,abs_mul y] at b
    have r := mul_le_mul gap (Real.abs_sin_le_abs.trans h) (abs_nonneg _) ((abs_nonneg y).trans gap)
    have j := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at j
    have k := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right j (θ^2)) nn) hl.le
    have i := mul_lt_mul_of_pos_right small t
    rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div] at i
    have m : C*(θ^2+θ^2)/L = 2*C*|θ| *|θ|/L := by rw [mul_assoc (2*C),← sq,sq_abs];ring
    rw [m] at k
    linarith [mul_le_mul_of_nonneg_left (a.trans (add_le_add_left (Real.abs_sub_sin_le θ) _)) hc.le]
  exact ⟨abs_nonpos_iff.mp z,abs_nonpos_iff.mp (h.trans z)⟩

theorem secondPartner {u : Plane → Plane} {K : Set Plane} {c ξ ε : ℝ} {p : Plane}
    (ha : p ∈ cutA u K c ξ ε) (hb : p ∉ cutB u K c ξ ε) :
    ∃ q ∈ cutA u K c ξ ε, slack u c p q < ε*dist p q := by
  by_contra! h
  apply hb
  refine ⟨ha,fun q hq => ?_⟩
  have k := h q hq
  unfold slack at k
  linarith
#print axioms supportUpper
#print axioms outwardTaylor
#print axioms angleCollapse
#print axioms secondPartner



theorem thinDebit {u : Plane → Plane} {k : NNReal} {c ε a : ℝ} {S : Set Plane}
    (hu : LipschitzWith k u) (hc : 0 ≤ c) (he : 0 < ε)
    (h : ∀ x ∈ S, X (jacobian u x) ≤ c ∧ c-X (jacobian u x) ≤ a*ε)
    (ms : MeasurableSet S) :
    debit u c ε S ≤ 2*c*a*μ.real S := by
  rw [debit,div_le_iff₀ he]
  have l : (∫ x in S, -Gc c (jacobian u x) ∂μ) ≤ ∫ _ in S, 2*c*(a*ε) ∂μ := by
    apply integral_mono_ae (gcInt c hu).neg.integrableOn (integrable_const _)
    filter_upwards [ae_restrict_mem ms] with x hx
    exact (lossBound c _ (h x hx).1).2.trans
      (mul_le_mul_of_nonneg_left (h x hx).2 (by positivity))
  rw [setIntegral_const,smul_eq_mul] at l
  linarith

theorem badProjection {ρ : Measure Plane} {P E : Set Plane} {g : Plane → ℝ} {ε C t : ℝ}
    (he : 0 < ε) (m : MeasurableSet E) (sub : E ⊆ Pᶜ)
    (fin : ρ Pᶜ ≠ ⊤) (small : C*ρ.real Pᶜ ≤ t) (nn : 0 ≤ C)
    (ig : IntegrableOn g E ρ) (h : ∀ x ∈ E, g x ≤ C*ε) :
    (∫ x in E, g x ∂ρ)/ε ≤ t := by
  rw [div_le_iff₀ he]
  have l : (∫ x in E, g x ∂ρ) ≤ ∫ _ in E, C*ε ∂ρ := by
    apply integral_mono_ae ig (integrableOn_const (measure_ne_top_of_subset sub fin))
    filter_upwards [ae_restrict_mem m] with x hx
    exact h x hx
  rw [setIntegral_const,smul_eq_mul] at l
  have b := (mul_le_mul_of_nonneg_left (measureReal_mono sub fin) nn).trans small
  linarith [mul_le_mul_of_nonneg_right b he.le]
#print axioms thinDebit
#print axioms badProjection
