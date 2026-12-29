import TDepth
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
def rayK (u : Plane → Plane) (c : ℝ) (p q : Plane) :=
  ‖fderiv ℝ (supportH u c p q) p‖

theorem outer_reduction {u v : Plane → Plane} {k : NNReal} {A : Mat} {K : Set Plane}
    {c ξ : ℝ} (hu : LipschitzWith k u) (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1)
    (hp : AffPer A u) (hc : 1 < c) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (hv : LipschitzWith c.toNNReal v) (per : AffPer A v) (eq : EqOn v u K)
    (hξ : 0 < ξ) (hξ' : ξ < 1/2)
    (S : ℕ → Set ℝ) (L : ℕ → ℝ → Mark) (m : EndIndex → ℝ)
    (chart10 : ∀ i, ∃ (V : Set ℝ) (p q ℓ : ℝ → Plane) (n : Z) (N : Plane →ₗ[ℝ] ℝ) (c : ℝ),
      MeasurableSet V ∧ Measurable p ∧ Measurable q ∧ S i = (V ∩ {w | positiveDir (p w-q w)}) ∩ liftCell p n ∧
      L i = (fun w => mark (p w) (q w)) ∧ InjOn ℓ V ∧
      ∀ w ∈ V, N (ℓ w) = c ∧ N (p w-q w) ≠ 0 ∧
        ∃ a : ℝ, ℓ w = p w + a • (p w-q w))
    (maximal10 : ∀ i w, w ∈ S i → ∃ p q, L i w = mark p q ∧
      outerPair u K c p q ∧ outerPair u K c q p)
    (P : ℕ → Set Plane) (f : ℕ → Plane → Plane) (Dg : ℕ → Plane → Op)
    (domain10 : ∀ i, MeasurableSet (P i))
    (deriv10 : ∀ i x, x ∈ P i → HasFDerivWithinAt (f i) (Dg i x) (P i) x)
    (inj10 : ∀ i, InjOn (f i) (P i))
    (dis10 : ∀ i j, i ≠ j → Disjoint (f i '' P i) (f j '' P j))
    (sub10 : (⋃ i, f i '' P i) ⊆ Kᶜ ∩ cell)
    (density10 : endWeight S L m univ = ENNReal.ofReal
      (2 * ∑' i, ∫ x in P i, |(Dg i x).det| * (c + (jacobian v (f i x)).det/c)))
    (β : ℝ → ℝ) (n : ℝ → ℕ) (group : ∀ t, Mark → Fin (n t))
    (σ : ∀ t, Fin (n t) → Measure Plane)
    (W : ∀ t, Fin (n t) → Plane → ℝ) (F : ∀ t, Fin (n t) → Plane → Mat)
    (B D O : ℝ → ℝ → Set Plane)
    (Q : ∀ t, Fin (n t) → Plane → Plane)
    (betaPos : ∀ t > 0, 0 < β t)
    (ownerMeas : ∀ t > 0, ∀ i, MeasurableSet (farOwner (direction ∘ bothEnds L) (endX u) c (group t) i))
    (nearMeas : MeasurableSet (nearOwner (direction ∘ bothEnds L) (endX u) c))
    (atomless : ∀ t > 0, ∀ i, NullSingletonClass (σ t i))
    (selectA : ∀ t > 0, ∀ i, ∀ᵐ x ∂σ t i, outerPair u K c x (Q t i x))
    (weightA : ∀ t > 0, ∀ i x, W t i x = dist x (Q t i x)/rayK u c x (Q t i x))
    (rotateGc : ∀ t > 0, ∀ i, ∀ᵐ x ∂σ t i, Gc c (F t i x) = Gc c (jacobian u x))
    (intGc : ∀ t > 0, ∀ i, Integrable (fun x => W t i x * -Gc c (F t i x)) (σ t i))
    (intTan : ∀ t > 0, ∀ i, Integrable (fun x => W t i x * tangentCost c (F t i x)) (σ t i))
    (measB : ∀ t > 0, ∀ ε, MeasurableSet (B t ε))
    (measD : ∀ t > 0, ∀ ε, MeasurableSet (D t ε))
    (measO : ∀ t > 0, ∀ ε, MeasurableSet (O t ε))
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
          bothEnds L z = mark (p z) (Q t i (p z)) ∧
          outerPair u K c (p z) (Q t i (p z)) ∧
          ∃ κ U y J J' : ℝ, 0 < κ ∧ κ = rayK u c (p z) (Q t i (p z)) ∧
            tangentCost c (F t i (p z)) = κ*U*(y+c) ∧ U*d z = J ∧ y*J = J' ∧
            m z = c*J+J' ∧ 0 ≤ m z)
    (nearA : ∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      debit u c ε (nearPart u K c ξ ε (β t) ∩ B t ε) ≤ t)
    (nearB : ∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      debit u c ε ((nearPart u K c ξ ε (β t) \ B t ε) ∩ D t ε) ≤ t)
    (nearC : ∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ x ∈ ((nearPart u K c ξ ε (β t) \ B t ε) \ D t ε) ∩ O t ε,
        ∃ q ∈ K, ∃ s : Plane, ∃ d ψ a b : ℝ, 0 < d ∧ 0 < ψ ∧ a ≤ ψ/8 ∧ b*d ≤ ψ/8 ∧
          let g := fun r : ℝ => supportH u c s q (s + (r/d) • (x-s))
          ContDiffOn ℝ 3 g (Icc 0 d) ∧ g 0 = 0 ∧
          iteratedDerivWithin 1 g (Icc 0 d) 0 = 0 ∧
          iteratedDerivWithin 2 g (Icc 0 d) 0 ≤ -ψ + 2*a ∧
          ∀ r ∈ Icc 0 d, ‖iteratedDerivWithin 3 g (Icc 0 d) r‖ ≤ 2*b)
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
        ∀ q ∈ cutA u K c ξ ε, slack u c x q < ε*dist x q → L₀ ≤ dist x q ∧
          (1+2*ξ)*ε*dist x q-C*(ν/L₀^2+Real.sqrt γ/L₀)*ε*dist x q-ε*err ε ≤
            slack u c x q) :
    (∀ i, MeasurableSet (firstChart S L i)) ∧
    InjOn (direction ∘ bothEnds L) (activeEnds (firstChart S L)) ∧
    (∀ t > 0, ∀ i, ∀ᵐ x ∂σ t i, ∀ y ∈ K, x ≠ y → slack u c x y = 0 →
      rayDir x y = rayDir x (Q t i x) →
      dist x y / rayK u c x y ≤ W t i x) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      lossK u c K (cutB u K c ξ ε) / ε ≤ (1+2*ξ)*outsideGain u c K + η := by
  have input (i) : MeasurableSet (S i) ∧ Measurable (L i) ∧ InjOn (L i) (S i) ∧
      ∀ w ∈ S i, positiveDir (L i w).2 := by
    obtain ⟨V,p,q,ℓ,k,N,b,mv,mp,mq,s,l,j,h⟩ := chart10 i
    rw [s,l]
    exact ⟨(mv.inter (directionFilter (mp.sub mq))).inter (liftMeas mp k),
      (projC.measurable.comp mp).prodMk (mp.sub mq),
      fun _ a _ d => liftUnique (n := k) (p := p) (q := q) ℓ j N b h ⟨a.1.1,a.2⟩ ⟨d.1.1,d.2⟩,fun _ a => a.1.2⟩
  have single := fun i => (input i).2.2.1
  have cp : 0 < c := by linarith
  refine ⟨firstMeas (fun i => (input i).1) (fun i => (input i).2.1) single,
    outerCount (c := c) hp hk.2.1 (uniqueEnd single (orientUnique (fun i => (input i).2.2.2))) ?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,q,e,a,b⟩ := maximal10 z.1 z.2.1 hz.1
    unfold bothEnds
    rw [e]
    split
    · exact ⟨q,p,markReverse p q,b⟩
    · exact ⟨p,q,rfl,a⟩
  · intro t ht i
    filter_upwards [selectA t ht i] with x h
    intro y hy ne sy a
    rw [weightA t ht]
    unfold rayK
    rw [sameSupportGradient hs cp hk hy h.2.1 ne h.2.2.1 sy h.2.2.2.1 a]
    exact div_le_div_of_nonneg_right (h.2.2.2.2 y hy sy a) (norm_nonneg _)
  have g := density10.le.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (gainArea cp hv hk.1 P f Dg domain10 deriv10 inj10 dis10 sub10)
      (by norm_num : (0:ℝ) ≤ 2)))
  rw [← outsideSame hu hv hp per hk.1 eq] at g
  let instFin : IsFiniteMeasure (endWeight S L m) := ⟨g.trans_lt ENNReal.ofReal_lt_top⟩
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top g
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (gainNN hu ha hp hc hk))] at r
  apply thm5_split hu hp hc hk hξ hξ' (endWeight S L m) (direction ∘ bothEnds L) (endX u) r
  intro t ht
  have b := betaPos t ht
  have aW (i x) : 0 ≤ W t i x := by
    rw [weightA t ht]
    exact div_nonneg dist_nonneg (norm_nonneg _)
  have w := fun i => And.intro (atomless t ht i) (And.intro (aW i)
    (And.intro (rotateGc t ht i) (And.intro (intGc t ht i) (intTan t ht i))))
  refine ⟨β t,n t,group t,σ t,W t,F t,fun _ => blockPoints u v c K,B t,D t,O t,
    b,ownerMeas t ht,nearMeas,?_,(fun ε => ⟨measB t ht ε,measD t ht ε,measO t ht ε⟩),?_,fun i => (w i).2.1,?_,?_,far3e hu hs ha hp hc hk reg hξ hξ' b ht,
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
    apply le_trans _ (measureReal_mono sub)
    apply farTransfer mi mf (intTan t ht i).integrableOn mp md area
    filter_upwards [j] with z h
    obtain ⟨l,e,_,κ,U,y,J,J',k,rfl,a,b',d',g',m'⟩ := h
    refine ⟨l,_,U,y,J,J',dist (p z) (Q t i (p z)),k,weightA t ht i _,a,b',d',g',m',?_⟩
    rw [e,dist_eq_norm]
    exact le_rfl
  · filter_upwards [nearC t ht] with ε h
    apply near4c
    intro x hx
    obtain ⟨q,hq,s,d,ψ,a,b,l,k,z,u₁,sm,val,d1,d2,d3⟩ := h x hx
    have top := outwardTaylor l sm val d1 d2 d3
    simp only [div_self l.ne',one_smul,add_sub_cancel] at top
    have v₁ := (supportUpper u c s q x).trans top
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
  · apply near4e hξ (fun ε => nearIn u K c ξ ε (β t) (B t ε) (D t ε) (O t ε) ∩
      cutA u K c ξ ε)
    obtain ⟨l,v,g,C,r,a,b,d,k,j⟩ := nearE t ht
    refine ⟨l,v,g,C,r,a,b,d,k,?_⟩
    filter_upwards [j] with ε h
    intro x hx
    obtain ⟨q,m,z⟩ := secondPartner hx.2 hx.1.1.1.1.1.2
    exact ⟨q,m,(h x hx q m z).1,z,(h x hx q m z).2⟩
#print axioms outer_reduction







