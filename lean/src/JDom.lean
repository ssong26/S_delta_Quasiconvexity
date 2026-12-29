import JSum
import JLocal
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}

theorem eligibleMeas (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) (j : Patch) :
    MeasurableSet (eligible u K c β j) := by
  have h := chargeMeas hs ha hp hc hk hb (fun _ : Fin 1 => j) 0
  simpa [charge] using h

theorem sliceOuter {j : Patch} (k : IsCompact (footGraph u K c β j)) (T : Set Plane) :
    sliceMeasure u K c β j T ≤ volume (crossCoord j.1 '' T) := by
  let V := toMeasurable volume (crossCoord j.1 '' T)
  have mv := measurableSet_toMeasurable volume (crossCoord j.1 '' T)
  have sub : T ⊆ crossCoord j.1 ⁻¹' V := fun p m =>
    subset_toMeasurable volume _ (mem_image_of_mem _ m)
  refine (measure_mono sub).trans ?_
  have h : Measurable (crossCoord j.1) := (crossMap j.1).continuous.measurable
  unfold sliceMeasure
  rw [Measure.map_apply (footMeas k) (mv.preimage h),Measure.restrict_apply
    ((mv.preimage h).preimage (footMeas k))]
  refine (measure_mono ?_).trans_eq (measure_toMeasurable (μ := volume) (crossCoord j.1 '' T))
  intro x m
  have a := m.1
  simp only [mem_preimage,footPoint,crossFrom] at a
  exact a

theorem endDomination (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K)
    {n : ℕ} {J : Fin n → Patch} {i : Fin n}
    (once : ∀ᵐ z ∂lineBase u K c, z ∈ eligible u K c β (J i) → z ∈ charge u K c β J i)
    (d : EndIndex → ℝ)
    (bound : ∀ T : Set EndIndex, MeasurableSet T → T ⊆ eligible u K c β (J i) →
      volume ((fun z => crossCoord (J i).1 (tilePair u K c z).1) '' (T ∩ activeEnds (lineS u K c))) ≤
        ∫⁻ z in T, ENNReal.ofReal (d z) ∂lineBase u K c) :
    (liveMeasure u K c β (J i)).restrict (blockPoints u v c K)ᶜ ≤
      Measure.map (fun z => (tilePair u K c z).1)
        (((lineBase u K c).restrict (liveCharge u K c β J i)).withDensity
          (fun z => ENNReal.ofReal (d z))) := by
  let j := J i
  let p := fun z => (tilePair u K c z).1
  let μ := (liveMeasure u K c β j).restrict (blockPoints u v c K)ᶜ
  let ν := lineBase u K c
  have mp : Measurable p := (tileMeas hs.continuous hk.1 c).fst
  have ml := liveMeas hk.1 j.1
  apply Measure.le_iff.mpr
  intro B mb
  let T := (p ⁻¹' B) ∩ (eligible u K c β j ∩ p ⁻¹' live K j.1)
  have mt : MeasurableSet T := (mp mb).inter ((eligibleMeas hs ha hp hc hk.1 hb j).inter (mp ml))
  let Y := p '' (T ∩ activeEnds (lineS u K c))
  have sub : B ≤ᵐ[μ] Y := by
    have a : ∀ᵐ x ∂μ, x ∈ live K j.1 :=
      ae_restrict_of_ae (ae_restrict_mem ml)
    filter_upwards [projectedCover hs ha hp hc hk hb hv eq j,a] with x h l m
    obtain ⟨z,k,e,rfl⟩ := h
    exact ⟨z,⟨⟨m,e,l⟩,k⟩,rfl⟩
  have le : μ ≤ sliceMeasure u K c β j :=
    Measure.restrict_le_self.trans (Measure.restrict_le_self.trans Measure.restrict_le_self)
  have h := (measure_mono_ae sub).trans ((le Y).trans (sliceOuter (footCompact hs ha hp hc hk.1 hb j) Y))
  unfold Y at h
  rw [image_image] at h
  refine (h.trans (bound T mt (fun _ m => m.2.1))).trans_eq ?_
  rw [Measure.map_apply mp mb,withDensity_apply _ (mp mb),Measure.restrict_restrict (mp mb)]
  refine congrArg (fun ρ : Measure EndIndex => ∫⁻ z, ENNReal.ofReal (d z) ∂ρ) ?_
  apply Measure.restrict_congr_set
  filter_upwards [once] with z a
  exact ⟨fun m => ⟨m.1,a m.2.1,m.2.2⟩,fun m => ⟨m.1,m.2.1.1,m.2.2⟩⟩
#print axioms eligibleMeas
#print axioms sliceOuter
#print axioms endDomination



