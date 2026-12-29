import AlphaMeas8
import TileLength8
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey
set_option maxHeartbeats 1200000 in
theorem bandLength8 {u : Plane → Plane} {A : Mat} (hs : ContDiff ℝ ∞ u) (hp : AffPer A u)
    {c C κ : ℝ} (cp : 0 < C)
    (N1 : ∀ s ∈ band8 u c, |Y (jacobian u s)| < X (jacobian u s))
    (N2 : ∀ s ∈ band8 u c, 0 < ‖fderiv ℝ (fun x => X (jacobian u x)) s‖)
    (N3 : ∀ L : ℝ, 0 < L → μH[1] {p ∈ unitTile | X (jacobian u p) = c ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian u p) τ‖ = c ∧
          |fderiv ℝ (fun x => X (jacobian u x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian u x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ)) :
    μH[1] (band8 u c) ≤ ENNReal.ofReal ((tileRange8.card:ℝ)*C) ∧
    ∀ L > (0:ℝ), μH[1] (low8 (alpha8 u) L ∩ band8 u c) ≤
      ENNReal.ofReal ((tileRange8.card:ℝ)*C*L^κ) := by
  let f := fun x => X (jacobian u x)
  have low (p) (h : p ∈ band8 u c) : alpha8 u p ≤ 1 := by
    have unit : ‖topRay8 u p‖ ≤ 1 := by
      unfold topRay8
      split
      · next e => exact e.choose_spec.1.le
      · simp
    apply le_of_mul_le_mul_left _ (N2 p h)
    rw [mul_one,← psiScale8 (u := u) _ (N2 p h)]
    exact ((fderiv ℝ f p).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) unit)
  suffices v : ∀ L > (0:ℝ), μH[1] (low8 (alpha8 u) L ∩ band8 u c) ≤
      ENNReal.ofReal ((tileRange8.card:ℝ)*C*L^κ) by
    have b := v 1 one_pos
    rw [Real.one_rpow,mul_one] at b
    have sub : band8 u c ⊆ low8 (alpha8 u) 1 ∩ band8 u c := by
      intro x h
      exact ⟨low x h,h⟩
    exact ⟨(measure_mono sub).trans b,v⟩
  intro L lp
  rw [mul_assoc]
  refine le_trans (measure_mono ?_) (tileLength8 (by positivity) (N3 L lp))
  rintro s ⟨l,h⟩
  refine ⟨h.1,(tileUnique s).1,?_⟩
  let n : Z := fun i => ⌊s i⌋
  have y : inTile s + shift n = s := sub_add_cancel _ _
  have e := translatedJac hp (hs.differentiable (by simp) (inTile s)) n
  rw [y] at e
  have k := N1 s h
  have d := translatedLevel8 hs hp (inTile s) n (by rwa [← e])
  change fderiv ℝ f (inTile s+shift n) = fderiv ℝ f (inTile s) at d
  rw [y] at d
  have ex : ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u s t‖ = X (jacobian u s) := by
    obtain ⟨τ,a⟩ := smoothTau hs k
    exact ⟨τ s,a.self_of_nhds.2⟩
  have spec : ‖topRay8 u s‖ = 1 ∧ ‖fderiv ℝ u s (topRay8 u s)‖ = X (jacobian u s) := by
    unfold topRay8
    rw [dite_eq_left ex]
    exact ex.choose_spec
  rw [← e]
  refine ⟨h.2,topRay8 u s,spec.1,by rw [jacAct8,spec.2];exact h.2,?_⟩
  change |fderiv ℝ f (inTile s) _| ≤ L*‖fderiv ℝ f (inTile s)‖
  rw [← d,mul_comm L]
  exact (psiScale8 (u := u) s (N2 s h)).le.trans (mul_le_mul_of_nonneg_left l (norm_nonneg _))
#print axioms bandLength8
