import JPoint
open Set MeasureTheory
noncomputable section
namespace Morrey

theorem endChain {S : Set ℝ} {x : ℝ} (mx : x ∈ S) (ud : UniqueDiffWithinAt ℝ S x)
    {p l t k b : ℝ → Plane} {u : Plane → Plane} {c : ℝ} {r : ℝ → ℝ}
    {P L T V B : Plane} (du : DifferentiableAt ℝ u (p x))
    (dp : HasDerivWithinAt p P S x) (dl : HasDerivWithinAt l L S x)
    (dt : HasDerivWithinAt t T S x) (dk : HasDerivWithinAt k V S x)
    (db : HasDerivWithinAt b B S x)
    (ht : ∀ y ∈ S, ‖t y‖ = 1)
    (hp : ∀ y ∈ S, p y = l y + r y • t y)
    (hv : ∀ y ∈ S, u (p y) = k y + (c*r y) • b y) :
    areaSign 0 (t x) P = areaSign 0 (t x) (L+r x • T) ∧
    areaSign 0 (b x) (fderiv ℝ u (p x) P) = areaSign 0 (b x) (V+(c*r x) • B) := by
  have dr : DifferentiableWithinAt ℝ r S x := by
    have h (y) (m : y ∈ S) : r y = inner ℝ (t y) (p y-l y) := by
      rw [hp y m, add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq,ht y m]
      ring
    exact (dt.differentiableWithinAt.inner ℝ
      (dp.differentiableWithinAt.sub dl.differentiableWithinAt)).congr h (h x mx)
  have a := ud.eq_deriv _ dp ((dl.add (dr.hasDerivWithinAt.smul dt)).congr hp (hp x mx))
  have d := du.hasFDerivAt.comp_hasDerivWithinAt x dp
  have g := ud.eq_deriv _ d ((dk.add ((dr.hasDerivWithinAt.const_mul c).smul db)).congr hv (hv x mx))
  constructor
  · rw [a];simp [areaSign];ring
  · rw [g];simp [areaSign];ring

theorem endSign {t b P Q : Plane} {y J H : ℝ} {s : Prop} [Decidable s]
    (orient : if s then 0 ≤ J else J ≤ 0)
    (axes : (areaSign 0 t P = J ∧ areaSign 0 b Q = H) ∨
      (areaSign 0 t P = -J ∧ areaSign 0 b Q = -H))
    (ratio : y * areaSign 0 t P = areaSign 0 b Q) :
    |areaSign 0 t P| = |J| ∧ y*|J| = (if s then H else -H) := by
  have k : y*J = H := by
    rcases axes with a|a <;> rw [a.1,a.2] at ratio <;> simpa using ratio
  constructor
  · rcases axes with a|a <;> simp [a.1]
  · split at orient
    · simp [*,abs_of_nonneg orient]
    · simp [*,abs_of_nonpos orient]
#print axioms endChain
#print axioms endSign

