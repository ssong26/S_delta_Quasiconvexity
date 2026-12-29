import KRegion
open scoped ContDiff
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
set_option maxHeartbeats 1500000 in
theorem concrete_reduction {u v : Plane → Plane} {k : NNReal} {A : Mat} {K : Set Plane}
    {c ξ : ℝ} (hu : LipschitzWith k u) (smoothU : ContDiff ℝ ∞ u) (strictA : X A < 1)
    (hp : AffPer A u) (hc : 1 < c) (hk : allowed u c K)
    (optimal : score u c K = bestH u c)
    (levelNull : volume {p : Plane | X (jacobian u p) = c} = 0)
    (N1 : ∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian u p) - c| < r →
      g ≤ X (jacobian u p) - |Y (jacobian u p)|)
    (N2 : ∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian u p) - c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    (N3 : ∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ unitTile | X (jacobian u p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian u p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian u x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian u x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ))
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (hv : LipschitzWith c.toNNReal v) (per : AffPer A v) (eq : EqOn v u K)
    (hξ : 0 < ξ) (hξ' : ξ < 1/2)
    (b : ℝ → ℝ)
    (B D : ℝ → ℝ → Set Plane)
    (nearA : ∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      debit u c ε (nearPart u K c ξ ε (Real.exp (b t)) ∩ B t ε) ≤ t)
    (nearB : ∀ t > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      debit u c ε ((nearPart u K c ξ ε (Real.exp (b t)) \ B t ε) ∩ D t ε) ≤ t)
    (nearD : ∀ t > 0, ∃ (ρ : Measure Plane) (len α : Plane → ℝ)
        (I : Set EndIndex) (p : EndIndex → Plane) (d : EndIndex → ℝ),
      MeasurableSet I ∧ I ⊆ nearOwner (direction ∘ bothEnds (lineMark u K c)) (endX u) c ∧
      Measurable p ∧ Measurable d ∧
      Measurable (fun x => len x*(Y (jacobian u x)+c)*α x) ∧
      Integrable (fun x => len x*(Y (jacobian u x)+c)*α x) ρ ∧
      ρ ≤ Measure.map p (((lineBase u K c).restrict I).withDensity (fun z => ENNReal.ofReal (d z))) ∧
      (∀ᵐ z ∂(lineBase u K c).restrict I, 0 ≤ d z ∧
        (Y (jacobian u (p z))+c)*α (p z)*d z = edgeM u v K c z ∧ 0 ≤ edgeM u v K c z ∧ len (p z) ≤ ‖(bothEnds (lineMark u K c) z).2‖) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ),
        debit u c ε (nearIn u K c ξ ε (Real.exp (b t)) (B t ε) (D t ε) (outwardRegion smoothU (one_pos.trans hc) hk reg) \ cutA u K c ξ ε) ≤
          (1/2+ξ)*(∫ x, len x*(Y (jacobian u x)+c)*α x ∂ρ) + t)
    (nearE : ∀ t > 0, ∃ L₀ ν γ C : ℝ, ∃ err : ℝ → ℝ,
      0 < L₀ ∧ C*ν < ξ*L₀^2/2 ∧ C*Real.sqrt γ < ξ*L₀/2 ∧
      Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ nearIn u K c ξ ε (Real.exp (b t)) (B t ε) (D t ε) (outwardRegion smoothU (one_pos.trans hc) hk reg) ∩ cutA u K c ξ ε,
        ∀ q ∈ cutA u K c ξ ε, slack u c x q < ε*dist x q → L₀ ≤ dist x q ∧
          (1+2*ξ)*ε*dist x q-C*(ν/L₀^2+Real.sqrt γ/L₀)*ε*dist x q-ε*err ε ≤
            slack u c x q) :
    (∀ i, MeasurableSet (lineS u K c i)) ∧
    InjOn (direction ∘ bothEnds (lineMark u K c)) (activeEnds (lineS u K c)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      lossK u c K (cutB u K c ξ ε) / ε ≤ (1+2*ξ)*outsideGain u c K + η := by
  -- Section 10 data for the estimates still supplied below.
  clear optimal N1 N2 N3
  have hs : ContDiff ℝ 1 u := smoothU.of_le (by simp)
  have ha := strictA.le
  have once := chartOnce hu.continuous hk hp
  refine ⟨once.1,once.2,?_⟩
  have cp : 0 < c := by linarith
  have g := (density10 hu.continuous hp hk hv cp eq per).le.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (fullArea hu hp ha hk hc hv per eq reg levelNull) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← outsideSame hu hv hp per hk.1 eq] at g
  let S := lineDomain u K c
  let L := lineMark u K c
  let m := edgeM u v K c
  let ν := endWeight S L m
  let _ : IsFiniteMeasure ν := ⟨g.trans_lt ENNReal.ofReal_lt_top⟩
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top g
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (gainNN hu ha hp hc hk))] at r
  intro η hη
  let t := η/5
  have ht : 0 < t := by unfold t;positivity
  let β := Real.exp (b t)
  have hb : 0 < β := Real.exp_pos _
  obtain ⟨δ,hδ,slice⟩ := farA hu hs ha hp hc hk reg hb hξ hξ'
  obtain ⟨n,patch,small,cover,transfer⟩ := farD hs ha hp hc hk hb hv eq per hδ
  have far := slice n patch small cover t ht
  let E := nearOwner (direction ∘ bothEnds L) (endX u) c
  have mi (i) : MeasurableSet (liveCharge u K c β patch i) :=
    (chargeMeas hs ha hp hc hk.1 hb patch i).inter
      ((liveMeas hk.1 _).preimage (tileMeas hu.continuous hk.1 c).fst)
  have bound (i : Fin n) :
      bill u K c β (patch i) ≤ ν.real (liveCharge u K c β patch i) := by
    let j := patch i
    obtain ⟨d,md,area,point⟩ := transfer i
    have gc : Continuous (fun x => -Gc c (jacobian u x)) :=
      (gcC.comp (continuous_const.prodMk (jacSmooth hs))).neg
    have ig : Integrable (costSlice u K c β j) (liveMeasure u K c β j) :=
      (sliceIntegrable hs ha hp hc hk hb j gc).mono_measure
        (Measure.restrict_le_self.trans Measure.restrict_le_self)
    have mf : Measurable (costSlice u K c β j) :=
      (sliceUSC hs ha hp hc hk.1 hb j.1).measurable.mul gc.measurable
    let _ := (sliceFinite (footCompact hs ha hp hc hk.1 hb j)).2
    let _ : NullSingletonClass (liveMeasure u K c β j) := by unfold liveMeasure projected;infer_instance
    change (∫ x, costSlice u K c β j x ∂liveMeasure u K c β j) ≤ _
    have bm : MeasurableSet (blockPoints u v c K) := (blockExceptional hs hv cp eq).measurableSet
    rw [← integral_add_compl bm ig,
      blockZero hs hv cp eq,zero_add]
    apply endpointTransfer (m := m) (mi i) mf ig.integrableOn (tileMeas hu.continuous hk.1 c).fst md area
    filter_upwards [point,ae_restrict_mem (mi i)] with z a h
    obtain ⟨nn,F,U,y,J,J',e,f,l,k,w,_⟩ := a
    have h₁ : tilePair u K c z ∈ maxGraph u K c β j.1 := h.1.1.1
    have pos := (half_pos hb).trans_le (sliceLower hc hb h₁.1)
    have wn : 0 ≤ sliceW u K c β j.1 (tilePair u K c z).1 :=
      h₁.2.symm ▸ div_nonneg dist_nonneg pos.le
    have maj := tangentMajor cp.le F
    rw [e] at maj
    refine ⟨nn,?_⟩
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left maj wn) nn).trans
    rw [far3dPoint F f pos h₁.2 l k,← w]
    rw [tileMark,dist_eq_norm]
    exact le_rfl
  have sum := chargeBound mi (fun i j h => (chargeDisjoint u K c β patch h).mono
      inter_subset_left inter_subset_left)
    (fun i => (chargeSeparate hs hp hb K c patch i).mono_left inter_subset_left) bound
  have Q := mul_le_mul_of_nonneg_left (sum.trans r) (show 0 ≤ 1/2+ξ by linarith)
  let N := fun ε => nearPart u K c ξ ε β
  let R := fun ε => nearIn u K c ξ ε β (B t ε) (D t ε) (outwardRegion smoothU (one_pos.trans hc) hk reg)
  have out : ∀ᶠ ε in 𝓝[>] (0:ℝ), ((N ε \ B t ε) \ D t ε) ∩ outwardRegion smoothU (one_pos.trans hc) hk reg = ∅ := by
    exact Eventually.of_forall fun ε => eq_empty_of_forall_notMem fun x hx =>
      disjoint_left.mp (outRegionDisjoint smoothU cp hk reg) hx.1.1.1.1.1 hx.2
  have first : ∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε (R ε \ cutA u K c ξ ε) ≤
      (1/2+ξ)*ν.real E + t := by
    obtain ⟨ρ,len,α,I,p,d,mi,sub,mp,md,mf,ig,area,j,a⟩ := nearD t ht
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
  have second : ∀ᶠ ε in 𝓝[>] (0:ℝ), R ε ∩ cutA u K c ξ ε = ∅ := by
    apply near4e hξ (fun ε => nearIn u K c ξ ε β (B t ε) (D t ε) (outwardRegion smoothU (one_pos.trans hc) hk reg) ∩
      cutA u K c ξ ε)
    obtain ⟨l,v,g,C,r,a,b,d,k,j⟩ := nearE t ht
    refine ⟨l,v,g,C,r,a,b,d,k,?_⟩
    filter_upwards [j] with ε h
    intro x hx
    obtain ⟨q,m,z⟩ := secondPartner hx.2 hx.1.1.1.1.1.2
    exact ⟨q,m,(h x hx q m z).1,z,(h x hx q m z).2⟩
  filter_upwards [far,far3e hu hs ha hp hc hk reg hξ hξ' hb ht,nearA t ht,
    nearB t ht,out,first,second,self_mem_nhdsWithin] with ε a e f l o y z he
  have ma := (trimAllowed hu.continuous hp hk.1 hk.2.1 (c-(1/2+ξ)*ε)).1.measurableSet
  change MeasurableSet (cutA u K c ξ ε) at ma
  change debit u c ε (K \ cutB u K c ξ ε) ≤ _
  rw [debitSplit hu c ε _ (farMeas u c β)]
  change debit u c ε (farPart u K c ξ ε β) + debit u c ε (N ε) ≤ _
  rw [debitSplit hu c ε (farPart _ _ _ _ _ _) ma]
  have sub : N ε ⊆ K := fun _ h => h.1.1
  have j := debitCut hu hk.1 reg (show 0 < ε from he) sub (B t ε)
  have d := debitCut hu hk.1 reg (show 0 < ε from he) (sdiff_subset.trans sub : N ε \ B t ε ⊆ K) (D t ε)
  have k := debitCut hu hk.1 reg (show 0 < ε from he)
    (sdiff_subset.trans (sdiff_subset.trans sub) : (N ε \ B t ε) \ D t ε ⊆ K) (outwardRegion smoothU (one_pos.trans hc) hk reg)
  have zero : debit u c ε ∅ = 0 := by simp [debit]
  rw [o,zero] at k
  have m₁ := debitSplit hu c ε (R ε) ma
  rw [z,zero] at m₁
  have te : t = η/5 := rfl
  simp only [R,nearIn,N,E,L,β] at a e f l y Q j d k m₁ ⊢
  linarith only [a,e,f,l,y,Q,j,d,k,m₁,te]
#print axioms concrete_reduction






