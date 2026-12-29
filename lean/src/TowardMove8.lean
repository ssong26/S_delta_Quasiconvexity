import SideMove8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 1500000 in
theorem towardMove8 {p p' s e e' t : Plane} {a b N η om om₂ : ℝ}
    (h : projection8 e true p s) (h' : projection8 e' true p' s)
    (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ N) (hp : 0 < η) (hs : η ≤ 1)
    (l : dist p' s ≤ om*dist p s) (ho : N*om ≤ η) (ho₂ : om₂*N^2 ≤ η^2)
    (test : b^2*dist p' s^2 ≤ om₂*a^2*dist p s^2)
    (angle : dist e e' ≤ N*(a+b)) (ray : dist e t ≤ 2*η*a) :
    dist p' (p-(dist p s-dist p' s) • t) ≤ 4*η*dist p s*a := by
  let d := dist p s
  let r := dist p' s
  have dp : 0 ≤ d := dist_nonneg
  have rp : 0 ≤ r := dist_nonneg
  have np : 0 < N := by linarith
  have e₁ : N*r ≤ η*d := by
    linarith only [mul_le_mul_of_nonneg_left l np.le,mul_le_mul_of_nonneg_right ho dp]
  have e₂ : N*r*b ≤ η*d*a := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left test (sq_nonneg N),
      mul_le_mul_of_nonneg_right ho₂ (show 0 ≤ a^2*d^2 by positivity)]
  have eq : p'-(p-(d-r) • t) = r • (e'-t)+d • (t-e) := by
    have h1 : p = s+d • e := by simpa [projection8] using h
    have h2 : p' = s+r • e' := by simpa [projection8] using h'
    rw [h1,h2]
    module
  have eq' : p'-(p-(d-r) • t) = r • (e'-e)+(d-r) • (t-e) := by
    rw [eq]
    module
  have q := norm_add_le (r • (e'-e)) ((d-r) • (t-e))
  by_cases hrd : r ≤ d
  · rw [norm_smul,norm_smul,Real.norm_of_nonneg rp,Real.norm_of_nonneg (sub_nonneg.mpr hrd),
      ← dist_eq_norm,← dist_eq_norm,dist_comm e' e,dist_comm t e] at q
    rw [dist_eq_norm p' (p-_),eq']
    change _ ≤ 4*η*d*a
    linarith only [q,mul_le_mul_of_nonneg_left angle rp,
      mul_le_mul_of_nonneg_left ray (sub_nonneg.mpr hrd),
      mul_le_mul_of_nonneg_right e₁ ha.le,e₂,show 0 ≤ η*r*a by positivity]
  · exfalso
    nlinarith
#print axioms towardMove8
