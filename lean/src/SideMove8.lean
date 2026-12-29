import SideAngle8
import AwayPoint8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem awayMove8 {p p' s e e' t : Plane} {a b N : ℝ}
    (h : projection8 e false p s) (h' : projection8 e' false p' s)
    (l : dist p' s ≤ dist p s)
    (ab : 0 ≤ a) (bb : 0 ≤ b)
    (angle : dist e e' ≤ (N-2)*(a+b)) (ray : dist e' t ≤ 2*b) :
    dist p (p'-(dist p s-dist p' s) • t) ≤ N*dist p s*(a+b) := by
  let d := dist p s
  let r := dist p' s
  have eq : p-(p'-(d-r) • t) = d • (e'-e)+(d-r) • (t-e') := by
    have h1 : p = s+(-d) • e := by simpa [projection8] using h
    have h2 : p' = s+(-r) • e' := by simpa [projection8] using h'
    rw [h1,h2]
    module
  have q := norm_add_le (d • (e'-e)) ((d-r) • (t-e'))
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ d from dist_nonneg),
    Real.norm_of_nonneg (show 0 ≤ d-r from sub_nonneg.mpr l),← dist_eq_norm,← dist_eq_norm,
    dist_comm e' e,dist_comm t e'] at q
  rw [dist_eq_norm p (p'-_),eq]
  change _ ≤ N*d*(a+b)
  have x : 0 ≤ d := dist_nonneg
  have y : 0 ≤ r := dist_nonneg
  linarith only [q,mul_le_mul_of_nonneg_left angle x,
    mul_le_mul_of_nonneg_left ray (show 0 ≤ d-r from sub_nonneg.mpr l),
    mul_nonneg x ab,mul_nonneg y bb]
#print axioms awayMove8

theorem awayBudget8 {b w d C R ε C₀ : ℝ} (he : 0 < ε) (hw : 0 < w)
    (hc : w ≤ C) (hr : 0 ≤ R) (h₀ : 0 < C₀) (large : 256*R*C ≤ C₀^2)
    (thin : C₀*Real.sqrt ε < b) (fit : b ≤ 2*w*d) :
    64*(ε*R) ≤ w*d^2 := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ C₀*Real.sqrt ε) (thin.le.trans fit) 2
  rw [mul_pow,Real.sq_sqrt he.le] at h
  apply le_of_mul_le_mul_left _ hw
  linarith only [h,mul_le_mul_of_nonneg_right large he.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hr he.le)]
#print axioms awayBudget8
