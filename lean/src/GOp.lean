import GammaTau
import CInt
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
/-- the larger singular value as a function of the linear map -/
def opX (T : Op) : ℝ := X (jet 0 T)
theorem jacJet (u : Plane → Plane) (p : Plane) : jacobian u p = jet 0 (fderiv ℝ u p) := by
  simp only [jet,zero_add,jacobian]
theorem jetAct (T : Op) (z : Plane) : action (jet 0 T) z = T z := by
  have := jacAct8 (fun x => T x) 0 z
  rw [jacJet,T.fderiv] at this;exact this

theorem jetEntry (i k : Fin 2) : ContDiff ℝ ∞ (fun T : Op => jet 0 T i k) := by
  fin_cases i <;> fin_cases k <;> simp [jet] <;> fun_prop
theorem opXSmooth {T : Op} (gap : |Y (jet 0 T)| < opX T) : ContDiffAt ℝ ∞ opX T := by
  have a (i j) := (jetEntry i j).contDiffAt (x := T)
  obtain ⟨l,r⟩ := abs_lt.mp gap
  unfold opX X Y at l r
  have p : 0 < P (jet 0 T) := by linarith
  have q : 0 < R (jet 0 T) := by linarith
  apply ContDiffAt.add
  · unfold P at *
    apply ContDiffAt.div_const
    apply ContDiffAt.sqrt
    · exact (((a 0 0).add (a 1 1)).pow 2).add (((a 1 0).sub (a 0 1)).pow 2)
    · intro e;rw [e,Real.sqrt_zero] at p;norm_num at p
  · unfold R at *
    apply ContDiffAt.div_const
    apply ContDiffAt.sqrt
    · exact (((a 0 0).sub (a 1 1)).pow 2).add (((a 1 0).add (a 0 1)).pow 2)
    · intro e;rw [e,Real.sqrt_zero] at q;norm_num at q

theorem eigenSmooth {T : Op} (gap : |Y (jet 0 T)| < opX T) (j : Bool) :
    ContDiffAt ℝ ∞ (fun T => eigen8 (jet 0 T) j) T := by
  have a (i j) := (jetEntry i j).contDiffAt (x := T)
  have b (i) : ContDiffAt ℝ ∞ (fun T => diag8 (jet 0 T) i) T :=
    (((opXSmooth gap).pow 2).sub ((a 0 i).pow 2)).sub ((a 1 i).pow 2)
  have o : ContDiffAt ℝ ∞ (fun T => off8 (jet 0 T)) T :=
    ((a 0 0).mul (a 0 1)).add ((a 1 0).mul (a 1 1))
  unfold eigen8
  cases j
  · exact (o.smul contDiffAt_const).add ((b 0).smul contDiffAt_const)
  · exact ((b 1).smul contDiffAt_const).add (o.smul contDiffAt_const)

theorem opLe (T : Op) (z : Plane) : ‖T z‖ ≤ opX T*‖z‖ := by
  have := jacOp (u := fun x => T x) 0
  rw [jacJet,T.fderiv] at this
  exact (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))

/-- first variation of the top singular value -/
theorem opXDeriv {T : Op} (d : DifferentiableAt ℝ opX T) (pos : 0 < opX T) {t : Plane} (ut : ‖t‖ = 1)
    (top : ‖T t‖ = opX T) (N : Op) : fderiv ℝ opX T N = ⟪(opX T)⁻¹ • T t,N t⟫ := by
  set b := (opX T)⁻¹ • T t
  have ub : ‖b‖ = 1 := by
    unfold b;rw [norm_smul,top,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  have bT : ⟪b,T t⟫ = opX T := by
    unfold b;rw [real_inner_smul_left,real_inner_self_eq_norm_sq,top];field_simp
  have z0 : T+(0:ℝ) • N = T := ContinuousLinearMap.ext fun x => by
    change T x+(0:ℝ) • N x = T x;rw [zero_smul,add_zero]
  let g := fun h : ℝ => opX (T+h • N)-(opX T+h*⟪b,N t⟫)
  have g0 : g 0 = 0 := by unfold g;rw [z0];ring
  have gm (h) : g 0 ≤ g h := by
    rw [g0]
    have a := opLe (T+h • N) t
    have e := (real_inner_le_norm b ((T+h • N) t))
    rw [ub,one_mul] at e
    have f : ⟪b,(T+h • N) t⟫ = opX T+h*⟪b,N t⟫ := by
      change ⟪b,T t+h • N t⟫ = _
      rw [inner_add_right,real_inner_smul_right,bT]
    rw [ut,mul_one] at a
    unfold g;linarith
  have dg : HasDerivAt g (fderiv ℝ opX T N-⟪b,N t⟫) 0 := by
    have l : HasDerivAt (fun h : ℝ => T+h • N) N 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const N).const_add T
    have a : HasDerivAt (fun h : ℝ => opX (T+h • N)) (fderiv ℝ opX T N) 0 := by
      have : HasFDerivAt opX (fderiv ℝ opX T) (T+(0:ℝ) • N) := by rw [z0];exact d.hasFDerivAt
      exact this.comp_hasDerivAt 0 l
    have c : HasDerivAt (fun h : ℝ => opX T+h*⟪b,N t⟫) ⟪b,N t⟫ 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const ⟪b,N t⟫).const_add (opX T)
    exact a.sub c
  have := (show IsLocalMin g 0 from Eventually.of_forall gm).hasDerivAt_eq_zero dg
  linarith
#print axioms opXDeriv
