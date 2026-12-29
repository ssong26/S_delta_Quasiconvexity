import SideMove8
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 3000000 in
theorem sideFacts8 {u : Plane → Plane} {c ε β γ C₀ Λ η m C k M δ : ℝ}
    {K : Set Plane} {nearest : Plane → Plane}
    (pos : 0 < ε) (small : ε < 1/16) (ec : ε < c) (h₀ : 1 ≤ C₀)
    (hm : 0 < m) (cp : 0 < C) (lp : 0 < Λ) (hp : η ≤ 1)
    (hΛ : 2*C ≤ Λ) (wide : 20 ≤ Λ) (scale : 2*C ≤ k*Λ^2)
    (hk : 0 < k) (hd : k < δ) (hM : 0 < M) (mk : 10*M*k ≤ m)
    {z : Plane × Plane} {i j : ℕ} {s e : Plane} {o : Bool}
    (mem : z ∈ class8 u c ε β γ C₀ Λ K (alpha8 u) nearest i j)
    (dir : dist e (rayDir z.1 z.2) ≤ η*Real.sqrt (dy8 i))
    (proj : projection8 e o z.1 s) (lev : s ∈ band8 u c)
    (lo : m*alpha8 u s ≤ psi8 u s) (hi : psi8 u s ≤ C*alpha8 u s)
    (err : |gap8 u c z.1-psi8 u s*dist z.1 s| ≤ psi8 u s*dist z.1 s/10)
    (rad : dist z.1 s ≤ C*Real.sqrt (dy8 i)/Λ)
    (near : dist z.1 s ≤ C*alpha8 u s/Λ^2)
    (al : Λ*Real.sqrt (dy8 i)/2 ≤ alpha8 u s) :
    let f := fun x => X (jacobian u x)
    (∀ x, dist x s < δ → ‖f x-f s-fderiv ℝ f s (x-s)‖ ≤ M*dist x s^2) →
    4*ε < gap8 u c z.1 ∧ 0 < tilt u c z.1 z.2 ∧
    0 < dist z.1 s ∧ 0 < alpha8 u s ∧ alpha8 u s ≤ 1 ∧ 0 < psi8 u s ∧
    dist z.1 s ≤ Real.sqrt (tilt u c z.1 z.2) ∧
    2*dist z.1 s ≤ k*alpha8 u s ∧
    Λ*Real.sqrt (tilt u c z.1 z.2) ≤ 2*alpha8 u s ∧
    dist e (rayDir z.1 z.2) ≤ alpha8 u s/10 ∧
    dist e (rayDir z.1 z.2) ≤ 2*Real.sqrt (tilt u c z.1 z.2) ∧
    gap8 u c z.1 ≤ 2*psi8 u s*dist z.1 s ∧
    psi8 u s/2 ≤ (if o then -(fderiv ℝ f s e) else fderiv ℝ f s e) := by
  intro f q
  have lt : C₀*Real.sqrt ε < gap8 u c z.1 := lt_of_not_ge mem.2.1
  have thin : 4*ε < gap8 u c z.1 := by
    have x : 4*ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith)
    exact lt_of_le_of_lt (by nlinarith [Real.sqrt_nonneg ε]) lt
  have gp := (show 0 < gap8 u c z.1 by linarith).trans_le (gapTilt8 ec _ mem.1)
  have fit : gap8 u c z.1 ≤ 2*psi8 u s*dist z.1 s := by linarith [(abs_le.mp err).2]
  have wp : 0 < psi8 u s*dist z.1 s := by linarith
  have w := pos_of_mul_pos_left wp dist_nonneg
  have d := pos_of_mul_pos_right wp w.le
  have a := pos_of_mul_pos_right (w.trans_le hi) cp.le
  have unit : ‖topRay8 u s‖ ≤ 1 := by
    unfold topRay8
    split
    · next e => exact e.choose_spec.1.le
    · simp
  have le : psi8 u s ≤ ‖fderiv ℝ f s‖ :=
    (show |fderiv ℝ f s (topRay8 u s)| ≤ _ from ((fderiv ℝ f s).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) unit))
  have ap : alpha8 u s ≤ 1 := by
    apply le_of_mul_le_mul_left _ (w.trans_le le)
    rw [mul_one]
    exact (psiScale8 (u := u) s (w.trans_le le)).symm.le.trans le
  have short : 2*dist z.1 s ≤ k*alpha8 u s := by
    apply le_of_mul_le_mul_right _ (pow_pos lp 2)
    linarith only [(le_div_iff₀ (pow_pos lp 2)).mp near,mul_le_mul_of_nonneg_right scale a.le]
  have qd : dist z.1 s < δ := by nlinarith
  have dir' := dir.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hp)
  have t := mem.2.2.2.1
  have y : Real.sqrt (dy8 i) ≤ 2*Real.sqrt (tilt u c z.1 z.2) := by
    have v := t.1
    unfold dy8 at v
    rw [pow_succ] at v
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    unfold dy8
    nlinarith [Real.sq_sqrt gp.le]
  have r : dist z.1 s ≤ Real.sqrt (tilt u c z.1 z.2) := by
    apply rad.trans
    rw [div_le_iff₀ lp]
    nlinarith [Real.sqrt_nonneg (tilt u c z.1 z.2)]
  refine ⟨thin,gp,d,a,ap,w,r,short,?_,?_,dir'.trans y,fit,?_⟩
  · linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt t.2) lp.le]
  · nlinarith [Real.sqrt_nonneg (dy8 i)]
  · apply sideSign8 d w proj (q _ qd)
    · rw [show f s = c from lev.2];exact err
    · nlinarith only [lo,mul_le_mul_of_nonneg_right mk a.le,
        mul_le_mul_of_nonneg_left short hM.le,mul_pos hM d]
#print axioms sideFacts8
