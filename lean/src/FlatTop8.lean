import E1Stage
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem flatAction8 (A : Mat) (le : X A ≤ |Y A|) (z : Plane) :
    ‖action A z‖ = X A * ‖z‖ := by
  have xp : 0 ≤ X A := add_nonneg (nn A).1 (nn A).2
  have d := diag8Det A
  have h : X A = |Y A| := by
    apply le_antisymm le
    unfold X Y
    exact abs_sub_le_iff.mpr ⟨by linarith [(nn A).2],by linarith [(nn A).1]⟩
  have l := diag8Trace A
  rw [h,sq_abs,sub_self] at l
  have a : diag8 A 0 = 0 := by nlinarith [congrArg (fun x : ℝ => x*diag8 A 0) l,sq_nonneg (off8 A)]
  have b : diag8 A 1 = 0 := by linarith
  have c : off8 A = 0 := by nlinarith
  have q : (X A*‖z‖)^2 - ‖action A z‖^2 =
      diag8 A 0*(z 0)^2-2*off8 A*z 0*z 1+diag8 A 1*(z 1)^2 := by
    rw [actionSq,mul_pow,nsq];unfold diag8 off8;ring
  rw [a,b,c] at q
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg xp (norm_nonneg _))).mp
  linarith
#print axioms flatAction8

def pickTop8 (P : Plane → Prop) : Plane := by
  classical
  exact if h : ∃ t, P t then h.choose else 0

theorem flatChoice8 {u : Plane → Plane} {s : Plane}
    (le : X (jacobian u s) ≤ |Y (jacobian u s)|) :
    topRay8 u s = pickTop8 (fun t => ‖t‖ = 1) := by
  have eq : (fun t : Plane => ‖t‖ = 1 ∧ ‖fderiv ℝ u s t‖ = X (jacobian u s)) =
      (fun t => ‖t‖ = 1) := by
    funext t
    apply propext
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    rw [← jacAct8,flatAction8 _ le,h,mul_one]
  exact congrArg pickTop8 eq
#print axioms flatChoice8
