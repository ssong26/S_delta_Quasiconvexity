import JRatio
open scoped RealInnerProductSpace
open Set MeasureTheory
noncomputable section
namespace Morrey

theorem farPoint {u : Plane → Plane} {K : Set Plane} {p q w : Plane} {c β : ℝ}
    {e : Facing} (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hb : 0 < β)
    (m : (p,q) ∈ arcPairs u K c β e)
    (tan : fderiv ℝ (fun x => slack u c x q) p w = 0) :
    let t := rayDir p q
    let b := rayDir (u p) (u q)
    let F := endFrame (jacobian u p) t b
    let U := (c-F 0 0)/sliceD u c e p q
    let y := endRatio c F
    Gc c F = Gc c (jacobian u p) ∧ 0 < U ∧
    tangentCost c F = sliceD u c e p q * U * (y+c) ∧
    U*|areaSign 0 (e.1 : Plane) w| = |areaSign 0 t w| ∧
    y*areaSign 0 t w = areaSign 0 b (fderiv ℝ u p w) := by
  intro t b F U y
  have he : 0 < sliceD u c e p q := (half_pos hb).trans_le (sliceLower hc hb m)
  obtain ⟨⟨_,_,_,x,n,s⟩,_⟩ := m
  have l : u p ≠ u q := dist_pos.mp ((mul_pos (by linarith : 0 < c) (dist_pos.mpr n)).trans_eq
    (sub_eq_zero.mp s))
  have ht : ‖t‖ = 1 := rayUnit n
  have hbb : ‖b‖ = 1 := rayUnit l
  have f : F 0 0 = ⟪b,fderiv ℝ u p t⟫ := by
    change ⟪b,action (jacobian u p) t⟫ = _
    rw [endAction]
  have a : 0 < c-F 0 0 := by
    have g := real_inner_le_norm b (fderiv ℝ u p t)
    have d := (spectral (jacobian u p) _ (Xnn _)).mpr le_rfl t
    rw [endAction,ht,mul_one] at d
    rw [hbb,one_mul] at g
    rw [f]
    linarith
  refine ⟨frameGc _ _ ht hbb,div_pos a he,?_,?_,?_⟩
  · unfold U
    rw [mul_div_cancel₀ _ he.ne']
    exact ratioCost a
  · let H := fderiv ℝ (fun x => slack u c x q) p
    have k : H (e.1 : Plane) = sliceD u c e p q := slackLinear hs n l _
    have j : H t = c-F 0 0 := by
      rw [f,show H t = c*⟪t,t⟫ - ⟪b,fderiv ℝ u p t⟫ from slackLinear hs n l _,
        real_inner_self_eq_norm_sq,ht,one_pow,mul_one]
    unfold U
    rw [← j,← k]
    exact tangentArea H tan (k.symm ▸ he) (j.symm ▸ a)
  · rw [← endAction]
    apply ratioArea ht a
    rw [endAction]
    exact sub_eq_zero.mp ((slackLinear hs n l w).symm.trans tan)

#print axioms farPoint
