import GTang
import GCount
import GOff
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
attribute [local irreducible] pert emb wave

def evOp (v : Plane) (i : Fin 2) : Op →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Plane v)
def linP : Op →L[ℝ] Plane := (evOp e0 0+evOp e1 1).smulRight e0+(evOp e0 1-evOp e1 0).smulRight e1
def linR : Op →L[ℝ] Plane := (evOp e0 0-evOp e1 1).smulRight e0+(evOp e0 1+evOp e1 0).smulRight e1
def col (v : Plane) : Op := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight v
theorem colOne (v : Plane) : col v e0 = v := by
  change (e0 0) • v = v;rw [show e0 0 = 1 by simp [e0,pair],one_smul]
theorem colTwo (v : Plane) : col v e1 = 0 := by
  change (e1 0) • v = 0;rw [show e1 0 = 0 by simp [e1,pair],zero_smul]
theorem linPSur : Function.Surjective linP := fun v => ⟨col v,by
  change ((col v e0) 0+(col v e1) 1) • e0+((col v e0) 1-(col v e1) 0) • e1 = v
  rw [colOne,colTwo];conv_rhs => rw [← planeSum v]
  simp⟩
theorem linRSur : Function.Surjective linR := fun v => ⟨col v,by
  change ((col v e0) 0-(col v e1) 1) • e0+((col v e0) 1+(col v e1) 0) • e1 = v
  rw [colOne,colTwo];conv_rhs => rw [← planeSum v]
  simp⟩
theorem sqrtZero {a b : ℝ} (h : Real.sqrt (a^2+b^2)/2 = 0) : a = 0 ∧ b = 0 := by
  have : a^2+b^2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp (by linarith)
  constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]
theorem linPZero {T : Op} (h : P (jet 0 T) = 0) : linP T = 0 := by
  obtain ⟨a,b⟩ := sqrtZero h
  change ((T e0) 0+(T e1) 1) • e0+((T e0) 1-(T e1) 0) • e1 = 0
  rw [show (T e0) 0+(T e1) 1 = 0 by simpa [jet] using a,show (T e0) 1-(T e1) 0 = 0 by simpa [jet] using b,zero_smul,zero_smul,add_zero]
theorem linRZero {T : Op} (h : R (jet 0 T) = 0) : linR T = 0 := by
  obtain ⟨a,b⟩ := sqrtZero h
  change ((T e0) 0-(T e1) 1) • e0+((T e0) 1+(T e1) 0) • e1 = 0
  rw [show (T e0) 0-(T e1) 1 = 0 by simpa [jet] using a,show (T e0) 1+(T e1) 0 = 0 by simpa [jet] using b,zero_smul,zero_smul,add_zero]
theorem noGap {M : Mat} (h : ¬|Y M| < X M) : P M = 0 ∨ R M = 0 := by
  have p : 0 ≤ P M := by unfold P;positivity
  have r : 0 ≤ R M := by unfold R;positivity
  by_contra c
  push_neg at c
  have p' := lt_of_le_of_ne p c.1.symm
  have r' := lt_of_le_of_ne r c.2.symm
  exact h (by unfold X Y;rw [abs_lt];constructor <;> linarith)

/-- for almost every perturbation all but countably many levels are good -/
theorem genericGood {A : Mat} {φ : Plane → Plane} (hs : ContDiff ℝ ∞ φ) (hp : Periodic2 φ) :
    ∀ᵐ w : Par, ∃ E : Set ℝ, E.Countable ∧ ∀ c > 1, c ∉ E → goodLevel (deform A (bend' φ w)) c := by
  have su : ContDiff ℝ ∞ (deform A φ) := (action A).contDiff.add hs
  filter_upwards [linearZeros su linP linPSur,linearZeros su linR linRSur,critCount su,critTauCount su] with w a b c d
  have e : deform A (bend' φ w) = bend' (deform A φ) w := by funext x;unfold deform bend';rw [add_assoc]
  rw [e]
  have J (x) : jacobian (bend' (deform A φ) w) x = jet 0 (grd (deform A φ) (x,w)) := jacJet _ _
  let v := bend' (deform A φ) w
  refine ⟨(fun p => X (jacobian v p)) '' (_ ∪ _ ∪ _ ∪ _),(((a.union b).union c).union d).image _,fun c hc n => ?_⟩
  have per : AffPer A v := by rw [← show deform A (bend' φ w) = v from e];exact deformPer A (fun x n => by unfold bend';rw [hp,pertPer])
  have g0 (p) (h : X (jacobian v p) = c) : |Y (jacobian v p)| < X (jacobian v p) := by
    by_contra k
    refine n ⟨p,Or.inl (Or.inl ?_),h⟩
    rcases noGap k with k | k
    · exact Or.inl (linPZero (by rw [← J];exact k))
    · exact Or.inr (linRZero (by rw [← J];exact k))
  exact goodOff (bendSmooth su w) per hc g0
    (fun p h k => n ⟨p,Or.inl (Or.inr ⟨okayEq.mpr (g0 p h),k⟩),h⟩)
    (fun p h k => n ⟨p,Or.inr k,h⟩)

theorem pertZero : pert 0 = fun _ => 0 := by
  funext x
  have := pertAdd 0 0 1 x
  rw [one_smul,one_smul,add_zero] at this
  simpa using this
#print axioms genericGood
