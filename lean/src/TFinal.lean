import TLift
import TTransfer
import TNear
import TParam
import TRay
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey

def nearIn (u : Plane → Plane) (K : Set Plane) (c ξ ε β : ℝ)
    (B D O : Set Plane) := ((nearPart u K c ξ ε β \ B) \ D) \ O

theorem thm5_reduction {u v : Plane → Plane} {k : NNReal} {A : Mat} {K : Set Plane}
    {c ξ : ℝ} (hu : LipschitzWith k u) (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1)
    (hp : AffPer A u) (hc : 1 < c) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (hv : LipschitzWith c.toNNReal v) (per : AffPer A v) (eq : EqOn v u K)
    (hξ : 0 < ξ) (hξ' : ξ < 1/2)
    (S : ℕ → Set ℝ) (L : ℕ → ℝ → Mark) (m : EndIndex → ℝ)
    (chart10 : ∀ i, ∃ (V : Set ℝ) (p q ℓ : ℝ → Plane) (n : Z) (N : Plane →ₗ[ℝ] ℝ) (c : ℝ),
      MeasurableSet V ∧ Measurable p ∧ Measurable q ∧ S i = V ∩ liftCell p n ∧
      L i = (fun w => mark (p w) (q w)) ∧ InjOn ℓ V ∧
      ∀ w ∈ V, N (ℓ w) = c ∧ N (p w-q w) ≠ 0 ∧
        ∃ a : ℝ, ℓ w = p w + a • (p w-q w))
    (dir10 : ∀ i x, x ∈ S i → positiveDir (L i x).2)
    (gain10 : endWeight S L m univ ≤ ENNReal.ofReal (2*outsideGain v c K))
    (β : ℝ → ℝ) (n : ℝ → ℕ) (group : ∀ t, Mark → Fin (n t))
    (σ : ∀ t, Fin (n t) → Measure Plane)
    (W : ∀ t, Fin (n t) → Plane → ℝ) (F : ∀ t, Fin (n t) → Plane → Mat)
    (B D O : ℝ → ℝ → Set Plane)
    (setup : ∀ t > 0, 0 < β t ∧
      (∀ i, MeasurableSet (farOwner (direction ∘ bothEnds L) (endX u) c (group t) i)) ∧
      MeasurableSet (nearOwner (direction ∘ bothEnds L) (endX u) c) ∧
      (∀ i, NullSingletonClass (σ t i) ∧ (∀ x, 0 ≤ W t i x) ∧
        (∀ᵐ x ∂σ t i, Gc c (F t i x) = Gc c (jacobian u x)) ∧
        Integrable (fun x => W t i x * -Gc c (F t i x)) (σ t i) ∧
        Integrable (fun x => W t i x * tangentCost c (F t i x)) (σ t i)) ∧
      (∀ ε, MeasurableSet (B t ε) ∧ MeasurableSet (D t ε) ∧ MeasurableSet (O t ε)))
    (farA : ∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      debit u c ε (farPart u K c ξ ε (β t) \ cutA u K c ξ ε) ≤
        (1/2+ξ)*(∑ i, ∫ x, W t i x * -Gc c (jacobian u x) ∂σ t i) + t)
    (farD : ∀ t > 0, ∀ i,
      Measurable (fun x => W t i x*tangentCost c (F t i x)) ∧
      ∃ (I : Set EndIndex) (p : EndIndex → Plane) (d : EndIndex → ℝ),
        MeasurableSet I ∧ I ⊆ farOwner (direction ∘ bothEnds L) (endX u) c (group t) i ∧
        Measurable p ∧ Measurable d ∧
        (σ t i).restrict (blockPoints u v c K)ᶜ ≤
          Measure.map p (((chartBase S L).restrict I).withDensity (fun z => ENNReal.ofReal (d z))) ∧
        ∀ᵐ z ∂(chartBase S L).restrict I, 0 ≤ d z ∧
          ∃ κ U y J J' len : ℝ, 0 < κ ∧ W t i (p z) = len/κ ∧
            tangentCost c (F t i (p z)) = κ*U*(y+c) ∧ U*d z = J ∧ y*J = J' ∧
            m z = c*J+J' ∧ 0 ≤ m z ∧ len ≤ ‖(bothEnds L z).2‖)
    (nearA : ∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      debit u c ε (nearPart u K c ξ ε (β t) ∩ B t ε) ≤ t)
    (nearB : ∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      debit u c ε ((nearPart u K c ξ ε (β t) \ B t ε) ∩ D t ε) ≤ t)
    (nearC : ∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ x ∈ ((nearPart u K c ξ ε (β t) \ B t ε) \ D t ε) ∩ O t ε,
        ∃ q ∈ K, ∃ d ψ a b : ℝ, 0 < d ∧ 0 < ψ ∧ a ≤ ψ/8 ∧ b*d ≤ ψ/8 ∧
          slack u c x q ≤ -ψ*d^2/2 + a*d^2 + b*d^3)
    (nearD : ∀ t > 0, ∃ (ρ : Measure Plane) (len α : Plane → ℝ)
        (I : Set EndIndex) (p : EndIndex → Plane) (d : EndIndex → ℝ),
      MeasurableSet I ∧ I ⊆ nearOwner (direction ∘ bothEnds L) (endX u) c ∧
      Measurable p ∧ Measurable d ∧
      Measurable (fun x => len x*(Y (jacobian u x)+c)*α x) ∧
      Integrable (fun x => len x*(Y (jacobian u x)+c)*α x) ρ ∧
      ρ ≤ Measure.map p (((chartBase S L).restrict I).withDensity (fun z => ENNReal.ofReal (d z))) ∧
      (∀ᵐ z ∂(chartBase S L).restrict I, 0 ≤ d z ∧
        (Y (jacobian u (p z))+c)*α (p z)*d z = m z ∧ 0 ≤ m z ∧ len (p z) ≤ ‖(bothEnds L z).2‖) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ),
        debit u c ε (nearIn u K c ξ ε (β t) (B t ε) (D t ε) (O t ε) \ cutA u K c ξ ε) ≤
          (1/2+ξ)*(∫ x, len x*(Y (jacobian u x)+c)*α x ∂ρ) + t)
    (nearE : ∀ t > 0, ∃ L₀ ν γ C : ℝ, ∃ err : ℝ → ℝ,
      0 < L₀ ∧ C*ν < ξ*L₀^2/2 ∧ C*Real.sqrt γ < ξ*L₀/2 ∧
      Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ nearIn u K c ξ ε (β t) (B t ε) (D t ε) (O t ε) ∩ cutA u K c ξ ε,
        ∃ q ∈ cutA u K c ξ ε, L₀ ≤ dist x q ∧ slack u c x q < ε*dist x q ∧
          (1+2*ξ)*ε*dist x q-C*(ν/L₀^2+Real.sqrt γ/L₀)*ε*dist x q-ε*err ε ≤
            slack u c x q) :
    (∀ i, MeasurableSet (firstChart S L i)) ∧
    InjOn (bothEnds L) (activeEnds (firstChart S L)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      lossK u c K (cutB u K c ξ ε) / ε ≤ (1+2*ξ)*outsideGain u c K + η := by
  have input := chartInputs chart10
  have single := fun i => (input i).2.2
  refine ⟨firstMeas (fun i => (input i).1) (fun i => (input i).2.1) single,
    uniqueEnd single (orientUnique dir10),?_⟩
  have cp : 0 < c := by linarith
  have g := gain10
  rw [← outsideSame hu hv hp per hk.1 eq] at g
  let instFin : IsFiniteMeasure (endWeight S L m) := ⟨g.trans_lt ENNReal.ofReal_lt_top⟩
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top g
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (gainNN hu ha hp hc hk))] at r
  apply thm5_split hu hp hc hk hξ hξ' (endWeight S L m) (direction ∘ bothEnds L) (endX u) r
  intro t ht
  obtain ⟨b,f,l,w,y⟩ := setup t ht
  refine ⟨β t,n t,group t,σ t,W t,F t,fun _ => blockPoints u v c K,B t,D t,O t,
    b,f,l,?_,y,?_,fun i => (w i).2.1,?_,?_,far3e hu hs ha hp hc hk reg hξ hξ' b ht,
    nearA t ht,nearB t ht,?_,?_,?_⟩
  · exact fun i => ⟨(blockExceptional hs hv cp eq).measurableSet,(w i).2.2.2⟩
  · have a (i) : (∫ x, W t i x * -Gc c (F t i x) ∂σ t i) =
        ∫ x, W t i x * -Gc c (jacobian u x) ∂σ t i := by
      apply integral_congr_ae
      filter_upwards [(w i).2.2.1] with x e
      rw [e]
    simp_rw [a]
    exact farA t ht
  · intro i
    let instNull := (w i).1
    exact blockZero hs hv cp eq _ _
  · intro i
    obtain ⟨mf,I,p,d,mi,sub,mp,md,area,j⟩ := farD t ht i
    exact (farTransfer mi mf (w i).2.2.2.2.integrableOn mp md area j).trans (measureReal_mono sub)
  · filter_upwards [nearC t ht] with ε h
    apply near4c
    intro x hx
    obtain ⟨q,hq,d,ψ,a,b,l,k,z,u₁,v₁⟩ := h x hx
    have hK : x ∈ K := hx.1.1.1.1.1
    have nn : 0 ≤ slack u c x q := sub_nonneg.mpr (by
      simpa only [Real.coe_toNNReal _ cp.le] using hk.2.2.dist_le_mul x hK q hq)
    exact ⟨d,ψ,a,b,_,l,k,z,u₁,nn,v₁⟩
  · obtain ⟨ρ,len,α,I,p,d,mi,sub,mp,md,mf,ig,area,j,a⟩ := nearD t ht
    have H : (∫ x, len x*(Y (jacobian u x)+c)*α x ∂ρ) ≤ (endWeight S L m).real I := by
      apply endpointTransfer mi mf ig mp md area
      filter_upwards [j] with z hz
      obtain ⟨l,e,hz',h⟩ := hz
      refine ⟨l,?_⟩
      simp only [mul_assoc] at e ⊢
      rw [e]
      exact mul_le_mul_of_nonneg_right h hz'
    filter_upwards [a] with ε b'
    exact b'.trans (add_le_add_left (mul_le_mul_of_nonneg_left (H.trans (measureReal_mono sub))
      (by linarith : 0 ≤ 1/2+ξ)) t)
  · exact near4e hξ (fun ε => nearIn u K c ξ ε (β t) (B t ε) (D t ε) (O t ε) ∩
      cutA u K c ξ ε) (nearE t ht)
#print axioms thm5_reduction



