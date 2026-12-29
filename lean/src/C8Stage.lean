import C8Exit
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem gapTilt8 {u : Plane → Plane} {K : Set Plane} {c ε β : ℝ}
    (e : ε < c) (z : Plane × Plane) (m : z ∈ pairs8 u c ε β K) :
    gap8 u c z.1 ≤ tilt u c z.1 z.2 := by
  obtain ⟨n,v⟩ := pair8Nonzero e m
  have l := real_inner_le_norm (rayDir (u z.1) (u z.2)) (fderiv ℝ u z.1 (rayDir z.1 z.2))
  have j := (fderiv ℝ u z.1).le_opNorm (rayDir z.1 z.2)
  rw [rayUnit v,one_mul] at l
  rw [rayUnit n,mul_one] at j
  exact sub_le_sub_left (l.trans (j.trans (jacOp _))) c

theorem C8proof {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) {K : Set Plane}
    {c ε β η R C : ℝ} (hk : allowed u c K) (hc : 0 < c) (cc : c ≤ C)
    (pos : 0 < ε) (e : ε < c) (pr : 0 < R)
    (M : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C)
    (hη : 0 < η) (small : 2*C*η < 1) (small' : 2*C*η+C*((1+4*C)*η)^2/2 ≤ 1/4)
    (z : Plane × Plane) (m : z ∈ pairs8 u c ε β K)
    (l : dist z.1 z.2 ≤ R) (a : Real.sqrt (tilt u c z.1 z.2) ≤ C*dist z.1 z.2)
    (b : ‖fderiv ℝ (supportH u c z.1 z.2) z.1‖ ≤ C*Real.sqrt (tilt u c z.1 z.2))
    (i : ℕ) (g : tilt u c z.1 z.2 ∈ bin8 i) (v : Plane) (hv : ‖v‖ = 1)
    (d : dist v (rayDir z.1 z.2) ≤ η*Real.sqrt (dy8 i)) :
    (∀ x : Plane, dist x z.1 ≤ η*dy8 i → dy8 i/4 ≤ fderiv ℝ (supportH u c z.1 z.2) x v) ∧
    (∀ r ∈ Icc (4*ε*R/dy8 i) (η*dy8 i), z.1-r • v ∉ K) := by
  obtain ⟨n,j⟩ := pair8Nonzero e m
  have gp : 0 < dy8 i := by unfold dy8;positivity
  have hi : dy8 i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have w : dy8 i/2 < tilt u c z.1 z.2 := by
    have t := g.1
    unfold dy8 at *
    rw [pow_succ] at t
    linarith
  have y : Real.sqrt (dy8 i) ≤ 2*C*dist z.1 z.2 := by
    have p : 0 < tilt u c z.1 z.2 := by linarith
    have h : Real.sqrt (dy8 i) ≤ 2*Real.sqrt (tilt u c z.1 z.2) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt p.le];linarith⟩
    linarith
  have cp := hc.trans_le cc
  have r := b.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt g.2) cp.le)
  refine ⟨fun x hx => (C8slope hs hc cp cc n j hv M gp hi hη small small' y d hx w.le r).2,?_⟩
  intro s h
  exact supportExit8 hs hk hc m.2.1 j m.2.2 hv gp l pos pr h.1 (fun x hx =>
    C8slope hs hc cp cc n j hv M gp hi hη small small' y d (hx.trans h.2) w.le r)
#print axioms gapTilt8
#print axioms C8proof
