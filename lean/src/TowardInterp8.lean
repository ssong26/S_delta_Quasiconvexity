import TowardTest8
open Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
set_option maxHeartbeats 1500000 in
theorem towardInterp8 {u : Plane → Plane} {p q s e : Plane} {M d c D : ℝ}
    (hp : p ≠ q) (hv : u p ≠ u q) (hd : 0 < d)
    (lev : X (jacobian u s) = c) (proj : p = s+d • e)
    (le : D ≤ d) (hm : 0 < M)
    (small : 16*(M*d^2) ≤ tilt u c p q)
    (angle : M*(d*dist e (rayDir p q)) ≤ tilt u c p q/8)
    (lip : ∀ x, dist (fderiv ℝ u x) (fderiv ℝ u s) ≤ M*dist x s)
    (quad : ∀ x, dist x p ≤ d → ‖fderiv ℝ u x-fderiv ℝ u p-
      fderiv ℝ (fderiv ℝ u) p (x-p)‖ ≤ M*dist x p^2) :
    ∀ r ∈ Ioo 0 D, let t := rayDir p q; let b := rayDir (u p) (u q)
      ⟪b,fderiv ℝ u (p-r • t) t⟫ + ⟪b,fderiv ℝ u (p-(D-r) • t) t⟫ ≤ 2*c-tilt u c p q/2 := by
  let F := fderiv ℝ u
  let t := rayDir p q
  let b := rayDir (u p) (u q)
  let g := fun r : ℝ => ⟪b,F (p-r • t) t⟫
  obtain ⟨L,h⟩ := towardLinear8 (F := F) (p := p) (d := d) (M := M) (rayUnit hp) (rayUnit hv)
    (fun x hx => (quad x hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg hx 2) hm.le))
  have eq : g 0 = c-tilt u c p q := by simp [g,F,b,t,tilt]
  have init : g 0 = ⟪b,F p t⟫ := by simp [g]
  have v : dist (p-d • t) s = d*dist e t := by
    rw [dist_eq_norm,show p-d • t-s = d • (e-t) by rw [proj,smul_sub];abel,
      norm_smul,Real.norm_of_nonneg hd.le,← dist_eq_norm]
  have l := lip (p-d • t)
  rw [v] at l
  have op : ‖F (p-d • t)‖ ≤ c + tilt u c p q/8 := by
    have u₁ := norm_sub_norm_le (F (p-d • t)) (F s)
    rw [← dist_eq_norm] at u₁
    have u₂ : ‖F s‖ ≤ c := (jacOp _).trans_eq lev
    linarith only [u₁.trans (l.trans angle),u₂]
  have q₁ := real_inner_le_norm b (F (p-d • t) t)
  have q₂ := (F (p-d • t)).le_opNorm t
  rw [show ‖t‖ = 1 from rayUnit hp,mul_one] at q₂
  rw [show ‖b‖ = 1 from rayUnit hv,one_mul] at q₁
  exact towardScalar8 (g := g) hd small (le_trans (by positivity) small) eq
    (q₁.trans (q₂.trans op)) (L := L) (fun r hr => by rw [init]; exact h r hr) le
#print axioms towardInterp8
