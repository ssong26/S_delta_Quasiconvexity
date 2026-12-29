import ESharp
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {k : NNReal} {A : Mat} {c : ℝ} {K : Set Plane}

theorem jacPeriodic (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (x : Plane) (n : Z) :
    jacobian u (x+shift n) = jacobian u x := by
  have h := ((hs.differentiable one_ne_zero) (x+shift n)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (shift n))
  have e : u ∘ (fun z => id z + shift n) = fun z => u z + action A (shift n) :=
    funext fun z => hp z n
  rw [e] at h
  have l := h.fderiv
  rw [fderiv_add_const] at l
  have d : fderiv ℝ u x = fderiv ℝ u (x+shift n) := by simpa using l
  unfold jacobian
  rw [d]

theorem bestRegular (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hs : ContDiff ℝ 1 u) (hc : 1 < c) :
    ∃ K, allowed u c K ∧ score u c K = bestH u c ∧ ∀ p ∈ K, X (jacobian u p) ≤ c := by
  obtain ⟨L,l,e⟩ := attainH hu ha hp hc
  let K := {p ∈ L | X (jacobian u p) ≤ c}
  have j : Continuous (jacobian u) := by
    have e : jacobian u = jet 0 ∘ fderiv ℝ u := by
      funext x
      simp only [Function.comp_apply,jet,zero_add,jacobian]
    rw [e]
    exact (jetC 0).comp (hs.continuous_fderiv one_ne_zero)
  have ok : allowed u c K := by
    refine ⟨l.1.inter (isClosed_le (Xc.comp j) (continuous_const (y := c))),?_,
      l.2.2.mono (fun _ h => h.1)⟩
    intro x h n
    exact ⟨l.2.1 x h.1 n,by rw [jacPeriodic hs hp];exact h.2⟩
  refine ⟨K,ok,?_,fun _ h => h.2⟩
  rw [← e,← payEq ok,← payEq l]
  apply integral_congr_ae
  filter_upwards [onK hu ha hp hc l] with x hx
  by_cases m : x ∈ L
  · have a : x ∈ K := ⟨m,hx m⟩
    simp [payoff,a,m]
  have a : x ∉ K := fun h => m h.1
  simp [payoff,a,m]

theorem gainNN (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) : 0 ≤ outsideGain u c K := by
  have cp : 0 < c := by linarith
  have ce := Real.coe_toNNReal _ cp.le
  have h : 1 < c.toNNReal := by rw [← NNReal.coe_lt_coe,ce,NNReal.coe_one];exact hc
  obtain ⟨v,hv,eq,per⟩ := periodicExtension A ha _ h K hk.2.1 u hp hk.2.2
  rw [outsideSame hu hv hp per hk.1 eq]
  apply integral_nonneg
  intro x
  change 0 ≤ c + (jacobian v x).det / c
  rw [← xyDet]
  have l := (jacBound hv x).trans_eq ce
  have z := Xnn (jacobian v x)
  have y : -c ≤ Y (jacobian v x) := by
    unfold X at l
    unfold Y
    linarith [(nn (jacobian v x)).1]
  have a := (le_div_iff₀ cp).mpr (show -c*c ≤ X (jacobian v x)*Y (jacobian v x) by
    nlinarith [mul_le_mul_of_nonneg_left y z])
  linarith
#print axioms jacPeriodic
#print axioms bestRegular
#print axioms gainNN

