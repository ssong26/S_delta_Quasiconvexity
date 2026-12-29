import EightAudit
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

def levelMap (f : Plane → ℝ) (i : Fin 2) (x : Plane) :=
  x i • e0 + f x • e1

theorem chooseAxis {f : Plane → ℝ} {p : Plane} (s : ContDiffAt ℝ 2 f p)
    (n : 0 < ‖fderiv ℝ f p‖) :
    ∃ i : Fin 2, ContDiffAt ℝ 2 (levelMap f i) p ∧ (fderiv ℝ (levelMap f i) p).det ≠ 0 := by
  have h (i) : ContDiffAt ℝ 2 (levelMap f i) p :=
    (show ContDiffAt ℝ 2 (fun x : Plane => x i) p by fun_prop).smul contDiffAt_const |>.add
      (s.smul contDiffAt_const)
  have col (i : Fin 2) (v : Plane) : fderiv ℝ (levelMap f i) p v =
      v i • e0 + fderiv ℝ f p v • e1 := by
    have a : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
    have b : HasDerivAt (fun t : ℝ => (p+t • v) i) (v i) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (v i)).const_add (p i)
    have d := (s.differentiableAt (by norm_num)).hasFDerivAt
    have g := ((h i).differentiableAt (by norm_num)).hasFDerivAt
    rw [show p = p+(0:ℝ) • v by simp] at d g
    have j := (g.comp_hasDerivAt (l := levelMap f i) 0 a).unique ((b.smul_const e0).add
      ((d.comp_hasDerivAt (l := f) 0 a).smul_const e1))
    simpa using j
  by_cases q : fderiv ℝ f p e1 = 0
  · have a : fderiv ℝ f p e0 ≠ 0 := by
      intro b
      apply (norm_pos_iff.mp n)
      ext v
      rw [show v = v 0 • e0 + v 1 • e1 by ext i; fin_cases i <;> simp [e0,e1,pair]]
      simp [q,b]
    exact ⟨1,h 1,by rw [opArea,col,col];simp [areaSign,e0,e1,pair] at a ⊢;exact a⟩
  · exact ⟨0,h 0,by rw [opArea,col,col];simp [areaSign,e0,e1,pair] at q ⊢;exact q⟩
#print axioms chooseAxis

