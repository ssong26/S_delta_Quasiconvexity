import DLocal
open MeasureTheory Filter Topology Set
noncomputable section
namespace Morrey

theorem theorem1 (d : ℝ) (hd : 0 < d) (A : Mat) (ha : X A ≤ 1)
    (u : Plane → Plane) {k : NNReal} (hl : LipschitzWith k u) (hp : AffPer A u)
    (K : Set Plane) (hclosed : IsClosed K) (hk : PerSet K)
    (hK : LipschitzOnWith (1+d).toNNReal u K)
    (hG : 0 ≤ ∫ x in Kᶜ, Gc (1+d) (jacobian u x) ∂μ) :
    0 ≤ ∫ x, S d (jacobian u x) ∂μ := by
  have hc : ((1+d).toNNReal : ℝ) = 1+d := Real.coe_toNNReal _ (by linarith)
  have hc1 : 1 < (1+d).toNNReal := by
    rw [← NNReal.coe_lt_coe,hc,NNReal.coe_one];linarith
  obtain ⟨v,hv,eq,per⟩ := periodicExtension A ha _ hc1 K hk u hp hK
  let b := fun x => (jacobian v x).det - (jacobian u x).det
  let g := fun x => Gc (1+d) (jacobian u x)
  let q := Kᶜ.indicator g
  have mq : MeasurableSet Kᶜ := hclosed.measurableSet.compl
  have ib : Integrable b μ := minusI (detInt hv) (detInt hl)
  have iq : Integrable q μ := (gcInt (1+d) hl).indicator mq
  have is : Integrable (fun x => S d (jacobian u x)) μ := by simpa using SI d 0 hl
  have mono : (fun x => E1 (jacobian v x) + d/(1+d)*(b x + q x)) ≤ᵐ[μ]
      (fun x => S d (jacobian u x)) := by
    filter_upwards [jacAgree hl hv] with x h
    have bound := jacBound hv x
    rw [hc] at bound
    by_cases hx : x ∈ K
    · have e := h (eq hx)
      rw [e] at bound
      unfold b q
      rw [e,indicator_of_notMem (show x ∉ Kᶜ from not_not.mpr hx),sub_self,add_zero,mul_zero,add_zero]
      exact (lemma2 d _ _ hd (YleX _)).2.1 bound
    · unfold q
      rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
      exact outsidePoint hd _ _ bound
  have h := integral_mono_ae (plusI (eInt hv) ((plusI ib iq).const_mul (d/(1+d)))) is mono
  have hb : (∫ x, b x ∂μ) = 0 := by
    unfold b
    rw [integral_sub (detInt hv) (detInt hl),detAffine A hv per,detAffine A hl hp,sub_self]
  have hq : 0 ≤ ∫ x, q x ∂μ := by
    unfold q
    rw [integral_indicator mq]
    exact hG
  refine le_trans ?_ h
  rw [integral_add (eInt hv) ((plusI ib iq).const_mul _),integral_const_mul,
    integral_add ib iq,hb,zero_add]
  exact add_nonneg (eAffine A ha hv per) (mul_nonneg (by positivity) hq)

theorem theorem1_periodic (d : ℝ) (hd : 0 < d) (A : Mat) (ha : X A ≤ 1)
    (φ : Plane → Plane) {k : NNReal} (hl : LipschitzWith k φ) (hp : Periodic2 φ)
    (K : Set Plane) (hc : IsClosed K) (hk : PerSet K)
    (hK : LipschitzOnWith (1+d).toNNReal (deform A φ) K)
    (hG : 0 ≤ ∫ x in Kᶜ, Gc (1+d) (jacobian (deform A φ) x) ∂μ) :
    0 ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  have hu : LipschitzWith (‖action A‖₊ + k) (deform A φ) := (action A).lipschitzWith.add hl
  exact (theorem1 d hd A ha _ hu (deformPer A hp) K hc hk hK hG).trans_eq
    (integral_congr_ae ((jacDeform A hl).mono fun x e => congrArg (S d) e))
#print axioms theorem1_periodic

theorem D_reduction (d : ℝ) (hd : 0 < d)
    (existsK : ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ → X A ≤ 1 → ellD d A < 0 →
      ∃ K : Set Plane, IsClosed K ∧ PerSet K ∧
        LipschitzOnWith (1+d).toNNReal (deform A φ) K ∧
        0 ≤ ∫ x in Kᶜ, Gc (1+d) (jacobian (deform A φ) x) ∂μ) :
    ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ →
      S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  apply S_reduction d hd
  intro A φ k hl hp ha he
  obtain ⟨K,hc,hk,hK,hG⟩ := existsK A φ hl hp ha he
  exact theorem1_periodic d hd A ha φ hl hp K hc hk hK hG
#print axioms theorem1
#print axioms D_reduction

