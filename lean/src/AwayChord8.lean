import B1Chord
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem chordGap8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} {c ε β : ℝ} (he : ε < c) {z : Plane × Plane}
    (hz : z ∈ pairs8 u c ε β K) :
    ∃ r ∈ Ioo 0 (dist z.1 z.2), gap8 u c (z.1-r • rayDir z.1 z.2) < ε := by
  obtain ⟨n,v⟩ := pair8Nonzero he hz
  obtain ⟨r,⟨hr,hl⟩,eq⟩ := chord8 hs n v
  let L := dist z.1 z.2
  let t := rayDir z.1 z.2
  let b := rayDir (u z.1) (u z.2)
  have h (x : ℝ) (hx : x ∈ Ioo 0 L)
      (g : ∀ r ∈ Ioo 0 L, ε ≤ gap8 u c (z.1-r • t)) :
      ⟪b,fderiv ℝ u (z.1-x • t) t⟫ ≤ c-ε := by
    have a := real_inner_le_norm b (fderiv ℝ u (z.1-x • t) t)
    have j := (fderiv ℝ u (z.1-x • t)).le_opNorm t
    rw [show ‖b‖ = 1 from rayUnit v,one_mul] at a
    rw [show ‖t‖ = 1 from rayUnit n,mul_one] at j
    exact (a.trans (j.trans (jacOp _))).trans (by have := g x hx; unfold gap8 at this; linarith)
  by_contra! H
  have h1 := h r ⟨hr,hl⟩ H
  have h2 := h (L-r) ⟨sub_pos.mpr hl,sub_lt_self _ hr⟩ H
  have le := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (show 0 ≤ L from dist_nonneg)
  rw [eq] at le
  have sl := hz.2.2
  unfold slack at sl
  unfold L at le
  linarith
#print axioms chordGap8
