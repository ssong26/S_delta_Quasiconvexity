import B1Chord
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
set_option maxHeartbeats 800000 in
theorem B1proof {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) :
    ∃ N > (0:ℝ), ∀ {K : Set Plane} {c ε β : ℝ}, ε < c →
      (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ z ∈ pairs8 u c ε β K,
      4*ε ≤ tilt u c z.1 z.2 → tilt u c z.1 z.2 ≤ 1 →
      Real.sqrt (tilt u c z.1 z.2) ≤ N*dist z.1 z.2 := by
  let F := fderiv ℝ u
  have j : ContDiff ℝ ∞ F := (contDiff_infty_iff_fderiv.mp hs).2
  obtain ⟨δ,hd,M,hM,h⟩ := quadraticError (f := F) compactCell
    (fun _ _ => (j.of_le (by simp) : ContDiff ℝ 2 F).contDiffAt)
  let N := max (1/δ) (Real.sqrt (6*M))
  refine ⟨N,by unfold N;positivity,?_⟩
  intro K c ε β e reg z m low hi
  obtain ⟨n,v⟩ := pair8Nonzero e m
  let p := z.1
  let q := z.2
  let L := dist p q
  let t := rayDir p q
  let b := rayDir (u p) (u q)
  let g := fun r : ℝ => ⟪b,F (p-r • t) t⟫
  let A := ⟪b,F p t⟫
  let B := ⟪b,fderiv ℝ F p t t⟫
  have ht : ‖t‖ = 1 := rayUnit n
  have hb : ‖b‖ = 1 := rayUnit v
  have l : 0 < L := dist_pos.mpr n
  by_cases d : L < δ
  · have err (r : ℝ) (mr : r ∈ Icc 0 L) : |g r-A+r*B| ≤ M*L^2 := by
      let x := p-r • t
      have a : dist x p = r := by
        unfold x;rw [dist_self_sub_left,norm_smul,ht,mul_one,Real.norm_eq_abs,abs_of_nonneg mr.1]
      let D := F x-F p-fderiv ℝ F p (x-p)
      have y : ‖D‖ ≤ M*L^2 := by
        have w := h p m.1.2 x (a.trans_lt (mr.2.trans_lt d))
        rw [a] at w
        exact w.trans (by gcongr;exact mr.1;exact mr.2)
      have w := norm_inner_le_norm (𝕜 := ℝ) b (D t)
      rw [Real.norm_eq_abs,hb,one_mul] at w
      have e₀ : ⟪b,D t⟫ = g r-A+r*B := by
        unfold D
        rw [show x-p = -(r • t) by unfold x;abel,map_neg,map_smul]
        simp [g,A,B,x,inner_add_right,inner_sub_right,real_inner_smul_right]
      rw [e₀] at w
      exact w.trans ((D.le_opNorm t).trans (by rw [ht,mul_one];exact y))
    obtain ⟨r,mr,y⟩ := chord8 hs n v
    change r ∈ Ioo 0 L at mr
    change (g r+g (L-r))*L = 2*dist (u p) (u q) at y
    have last : g L ≤ c := by
      unfold g
      rw [show p-L • t = q by unfold L t; rw [rayScale];abel]
      have a := real_inner_le_norm b (F q t)
      have w := (F q).le_opNorm t
      rw [hb,one_mul] at a
      rw [ht,mul_one] at w
      exact a.trans (w.trans ((jacOp q).trans (reg q m.2.1)))
    have k : (c-ε)*2 < g r+g (L-r) := by
      have a : c*L-dist (u p) (u q) < ε*L := m.2.2
      apply lt_of_mul_lt_mul_right _ l.le
      linarith only [a,y]
    change 4*ε ≤ c-A at low
    have fin : c-A ≤ 6*M*L^2 := by
      linarith only [last,k,low,(abs_le.mp (err r ⟨mr.1.le,mr.2.le⟩)).2,
        (abs_le.mp (err (L-r) ⟨by linarith [mr.2],by linarith [mr.1]⟩)).2,
        (abs_le.mp (err L ⟨l.le,le_rfl⟩)).1]
    exact (Real.sqrt_le_sqrt fin).trans (by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_sq l.le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) l.le)
  · have a : 1 ≤ N*L := (div_le_iff₀ l).mp
      ((one_div_le_one_div_of_le hd (le_of_not_gt d)).trans (le_max_left _ _))
    exact (Real.sqrt_le_one.mpr hi).trans a
#print axioms B1proof

