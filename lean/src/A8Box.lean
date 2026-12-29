import A8Debit
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey

theorem cross8 (e : Facing) (x y : Plane) :
    |crossCoord e x-crossCoord e y| ≤ dist x y := by
  have h := frameDot (mem_sphere_zero_iff_norm.mp e.1.property) (x-y) (x-y)
  rw [real_inner_self_eq_norm_sq] at h
  rw [dist_eq_norm,show crossCoord e x-crossCoord e y = areaSign 0 e.1 (x-y) by
    simp [crossCoord,areaSign];ring]
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs]
  nlinarith [sq_nonneg ⟪(e.1 : Plane),x-y⟫]

theorem box8 {S : Set Plane} (p : Plane) (e : Facing) {d D : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D)
    (h : ∀ x ∈ S, |crossCoord e x-crossCoord e p| ≤ 2*d ∧ dist x p ≤ 2*D) :
    volume S ≤ ENNReal.ofReal d * ENNReal.ofReal (16*D) := by
  let a := crossCoord e p
  let b := ⟪(e.1 : Plane),p⟫
  let I := Icc (a-2*d) (a+2*d)
  let J := Icc (b-2*D) (b+2*D)
  have sub : S ⊆ rotated e '' (I ×ˢ J) := by
    intro x m
    obtain ⟨g,k⟩ := h x m
    have l := norm_inner_le_norm (𝕜 := ℝ) (e.1 : Plane) (x-p)
    rw [Real.norm_eq_abs,inner_sub_right,mem_sphere_zero_iff_norm.mp e.1.property,one_mul,
      ← dist_eq_norm] at l
    have j := abs_le.mp (l.trans k)
    rw [abs_le] at g
    refine ⟨(crossCoord e x,⟪(e.1 : Plane),x⟫),⟨?_,?_⟩,?_⟩
    · change crossCoord e x ∈ Icc (crossCoord e p-2*d) (crossCoord e p+2*d)
      constructor <;> linarith
    · change ⟪(e.1 : Plane),x⟫ ∈ Icc (b-2*D) (b+2*D)
      unfold b;constructor <;> linarith
    · rw [rotatedEq,fromCross]
  refine (measure_mono sub).trans_eq ?_
  rw [← (rotatedMP e).map_eq,Measure.map_apply (rotated e).measurable
    ((rotated e).measurableSet_image.mpr (measurableSet_Icc.prod measurableSet_Icc)),
    (rotated e).injective.preimage_image,Measure.prod_prod]

  rw [Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul hd]
  congr 1
  ring
#print axioms cross8
#print axioms box8

