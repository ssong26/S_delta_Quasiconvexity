import JDom
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}

set_option maxHeartbeats 2800000 in
theorem farTransferPatch (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K) (per : AffPer A v) :
    ∃ r > (0:ℝ), ∀ {n : ℕ} (patch : Fin n → Patch) (i : Fin n),
      (∀ x ∈ ((patch i).2 : Set Plane), ∀ y ∈ ((patch i).2 : Set Plane), dist x y ≤ r) →
      (∀ᵐ z ∂lineBase u K c, z ∈ eligible u K c β (patch i) → z ∈ charge u K c β patch i) →
      let j := patch i
      let I := liveCharge u K c β patch i
      let p := fun z => (tilePair u K c z).1
      ∃ d : EndIndex → ℝ, Measurable d ∧
        (liveMeasure u K c β j).restrict (blockPoints u v c K)ᶜ ≤
          Measure.map p (((lineBase u K c).restrict I).withDensity (fun z => ENNReal.ofReal (d z))) ∧
        ∀ᵐ z ∂(lineBase u K c).restrict I, 0 ≤ d z ∧
          ∃ F : Mat, ∃ U y J J' : ℝ,
            Gc c F = Gc c (jacobian u (p z)) ∧
            tangentCost c F = sliceD u c j.1 (p z) (tilePair u K c z).2 * U * (y+c) ∧
            U*d z = J ∧ y*J = J' ∧ edgeM u v K c z = c*J+J' ∧ 0 ≤ edgeM u v K c z := by
  obtain ⟨r,hr,g⟩ := chartSpeeds hs ha hp hc hk hb hv eq per
  refine ⟨r,hr,?_⟩
  intro n patch i small once j I p
  choose d md point area using g j small
  let D := fun z : EndIndex => d z.1 z.2.2 z.2.1
  have mD : Measurable D := by
    apply measurable_from_prod_countable_right
    intro a
    apply measurable_from_prod_countable_left
    intro b
    exact md a b
  have ms := (chartOnce hs.continuous hk hp).1
  refine ⟨D,mD,endDomination hs ha hp hc hk hb hv eq once D ?_,?_⟩
  · intro T mt sub
    apply endImage _ ms _ mt _ D
    intro a b W mw l e
    exact area a b W mw (fun w m => ⟨l m,sub (e w m)⟩)
  · have mi : MeasurableSet I := (chargeMeas hs ha hp hc hk.1 hb patch i).inter
      ((liveMeas hk.1 _).preimage (tileMeas hs.continuous hk.1 c).fst)
    rw [ae_restrict_iff' mi]
    apply (endAE (lineS u K c) _).mpr
    intro a b
    rw [ae_restrict_iff' (ms a)]
    filter_upwards [point a b] with x h m l
    exact h ⟨m,l.1.1⟩
#print axioms farTransferPatch

