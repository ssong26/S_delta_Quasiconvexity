import E2Area
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem chartNormal8 {u : Plane → Plane} {p s e : Plane} {o : Bool} {c m K C Λ : ℝ}
    (hm : 0 < m) (hk : 0 ≤ K) (hl : 0 < Λ) (wide : 2*K*C ≤ m*Λ^2)
    (line : projection8 e o p s) (lev : X (jacobian u s) = c)
    (pos : 0 < gap8 u c p) (scale : m*alpha8 u s ≤ psi8 u s)
    (err : |gap8 u c p-psi8 u s*dist p s| ≤ psi8 u s*dist p s/10)
    (d : dist p s ≤ C*alpha8 u s/Λ^2) :
    let f := fun x => X (jacobian u x)
    m ≤ ‖fderiv ℝ f s‖ →
    ‖f p-f s-fderiv ℝ f s (p-s)‖ ≤ K*dist p s^2 →
    |⟪levelNormal f s,e⟫| ≤ 2*alpha8 u s := by
  intro f reg quad
  have l : f s = c := lev
  change 0 < c-f p at pos
  have n : 0 < dist p s := dist_pos.mpr (by rintro rfl;linarith)
  have a : 0 ≤ alpha8 u s := abs_nonneg _
  have h : 2*K*dist p s ≤ psi8 u s := by
    refine le_trans ?_ scale
    have w := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < Λ^2)).mp d)
      (by positivity : 0 ≤ 2*K)
    apply le_of_mul_le_mul_right _ (show 0 < Λ^2 by positivity)
    linarith [mul_le_mul_of_nonneg_right wide a]
  have eq : |fderiv ℝ f s (p-s)| = dist p s * |fderiv ℝ f s e| := by
    unfold projection8 at line
    rw [show p-s = (if o then dist p s else -dist p s) • e from
      sub_eq_iff_eq_add'.mpr line,map_smul,smul_eq_mul,abs_mul]
    split <;> simp [abs_of_pos n]
  have bound : |fderiv ℝ f s e| ≤ 2*psi8 u s := by
    apply le_of_mul_le_mul_left _ n
    rw [← eq]
    rw [Real.norm_eq_abs,l] at quad
    change |c-f p-psi8 u s*dist p s| ≤ _ at err
    have v := mul_le_mul_of_nonneg_right h n.le
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp err).2,(abs_le.mp quad).1,(abs_le.mp quad).2,
      show 0 ≤ K*dist p s^2 by positivity]
  have gn : ‖grad f s‖ = ‖fderiv ℝ f s‖ := by simp [grad]
  have pp := hm.trans_le reg
  rw [levelNormal,real_inner_smul_left,ev,der,abs_mul,gn,abs_of_pos (inv_pos.mpr pp),
    inv_mul_eq_div,div_le_iff₀ pp]
  rw [psiScale8 s pp] at bound
  exact bound.trans_eq (by unfold f;ring)
#print axioms chartNormal8
