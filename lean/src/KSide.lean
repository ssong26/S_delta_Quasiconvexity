import KSupport
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

theorem pickSide {a v w : Plane} (ha : ‖a‖ = 1)
    (hv : areaSign 0 a v ≤ 0) (hw : 0 ≤ areaSign 0 a w)
    (B : Plane →L[ℝ] ℝ) :
    B v ≤ ‖B‖*|⟪a,v⟫| ∨ B w ≤ ‖B‖*|⟪a,w⟫| := by
  let b := (InnerProductSpace.toDual ℝ Plane).symm B
  have e (x : Plane) : B x = ⟪b,x⟫ := by
    change B x = (InnerProductSpace.toDual ℝ Plane b) x
    rw [show InnerProductSpace.toDual ℝ Plane b = B from LinearIsometryEquiv.apply_symm_apply _ _]
  have bound (x : Plane) (l : areaSign 0 a b * areaSign 0 a x ≤ 0) : B x ≤ ‖B‖*|⟪a,x⟫| := by
    rw [e,frameDot ha]
    refine (add_le_of_nonpos_right l).trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h := norm_inner_le_norm (𝕜 := ℝ) a b
    simpa [ha,b,Real.norm_eq_abs] using h
  rcases le_total 0 (areaSign 0 a b) with m|m
  · exact Or.inl (bound v (mul_nonpos_of_nonneg_of_nonpos m hv))
  · exact Or.inr (bound w (mul_nonpos_of_nonpos_of_nonneg m hw))

theorem twoSideBase {u : Plane → Plane} {s p q a x y : Plane} {c C H D A : ℝ}
    (hc : 0 < c) (n : s ≠ q) (ne : u p ≠ u q) (reg : X (jacobian u s) ≤ c)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (ha : ‖a‖ = 1) (left : areaSign 0 a (x-s) ≤ 0) (right : 0 ≤ areaSign 0 a (y-s))
    (data : ∀ z ∈ ({x,y} : Set Plane), dist z s ≤ D ∧ A ≤ slack u c z q ∧
      |⟪a,z-s⟫| ≤ H*dist z s^2 ∧
      ‖u z-u s-fderiv ℝ u s (z-s)‖ ≤ C*dist z s^2) :
    A-(2*c*H+C+c/(2*dist s q))*D^2 ≤ supportH u c p q s := by
  have h (z) (m : z ∈ ({x,y} : Set Plane))
      (l : linearSupport u c p q s (z-s) ≤ ‖linearSupport u c p q s‖*|⟪a,z-s⟫|) :
      A-(2*c*H+C+c/(2*dist s q))*D^2 ≤ supportH u c p q s := by
    obtain ⟨d,r,g,b⟩ := data z m
    have k := (r.trans (supportUpper u c p q z)).trans (supportQuad hc n ne b)
    have t := l.trans (mul_le_mul (linearSupportNorm hc n ne reg) g (abs_nonneg _) (by positivity))
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg d 2)
      (show 0 ≤ 2*c*H+C+c/(2*dist s q) by positivity)
    linarith
  rcases pickSide ha left right (linearSupport u c p q s) with l|l
  · exact h x (by simp) l
  · exact h y (by simp) l
#print axioms pickSide
#print axioms twoSideBase
