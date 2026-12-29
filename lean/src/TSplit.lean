import TCount
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
def debit (u : Plane → Plane) (c ε : ℝ) (S : Set Plane) :=
  (∫ p in S, -Gc c (jacobian u p) ∂μ) / ε
def cutA (u : Plane → Plane) (K : Set Plane) (c ξ ε : ℝ) :=
  trimK u K (c-(1/2+ξ)*ε)
def farZone (u : Plane → Plane) (c β : ℝ) :=
  {p | X (jacobian u p) ≤ c-β}
def farPart (u : Plane → Plane) (K : Set Plane) (c ξ ε β : ℝ) :=
  (K \ cutB u K c ξ ε) ∩ farZone u c β
def nearPart (u : Plane → Plane) (K : Set Plane) (c ξ ε β : ℝ) :=
  (K \ cutB u K c ξ ε) \ farZone u c β

theorem debitSplit {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    (c ε : ℝ) (S : Set Plane) {T : Set Plane} (m : MeasurableSet T) :
    debit u c ε S = debit u c ε (S ∩ T) + debit u c ε (S \ T) := by
  unfold debit
  have i : Integrable (fun p => -Gc c (jacobian u p)) μ := (gcInt c hu).neg
  rw [← add_div,integral_inter_add_sdiff m i.integrableOn]

theorem farMeas (u : Plane → Plane) (c β : ℝ) : MeasurableSet (farZone u c β) := by
  have m : Measurable (fun p => X (jacobian u p)) := by
    simpa only [zero_add] using xM 0 u
  exact measurableSet_le m measurable_const
def tangentCost (c : ℝ) (F : Mat) := (c-F 0 0)*(c+F 1 1)+F 0 1*F 1 0

theorem tangentMajor {c : ℝ} (hc : 0 ≤ c) (F : Mat) :
    -Gc c F ≤ tangentCost c F := by
  have l : F 0 0-F 1 1 ≤ 2*R F := by
    nlinarith [(squares F).2,sq_nonneg (F 1 0+F 0 1),(nn F).2]
  unfold tangentCost Gc
  rw [Matrix.det_fin_two]
  linarith [mul_le_mul_of_nonneg_left l hc]

theorem thm5_split {u : Plane → Plane} {k : NNReal} {K : Set Plane} {A : Mat}
    {c ξ : ℝ} (hu : LipschitzWith k u) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hξ : 0 < ξ) (_hξ' : ξ < 1/2)
    (ν : Measure EndIndex) [IsFiniteMeasure ν]
    (key : EndIndex → Tor × Plane) (X₀ : Tor → ℝ)
    (gain10 : ν.real univ ≤ 2*outsideGain u c K)
    (pieces : ∀ t : ℝ, 0 < t →
      ∃ (β : ℝ) (n : ℕ) (group : Tor × Plane → Fin n)
        (σ : Fin n → Measure Plane) (W : Fin n → Plane → ℝ)
        (F : Fin n → Plane → Mat) (E : Fin n → Set Plane)
        (badA badB out : ℝ → Set Plane),
        0 < β ∧
        (∀ i, MeasurableSet (farOwner key X₀ c group i)) ∧
        MeasurableSet (nearOwner key X₀ c) ∧
        (∀ i, MeasurableSet (E i) ∧
          Integrable (fun x => W i x * -Gc c (F i x)) (σ i) ∧
          Integrable (fun x => W i x * tangentCost c (F i x)) (σ i)) ∧
        (∀ ε, MeasurableSet (badA ε) ∧ MeasurableSet (badB ε) ∧ MeasurableSet (out ε)) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε (farPart u K c ξ ε β \ cutA u K c ξ ε) ≤
          (1/2+ξ)*(∑ i, ∫ x, W i x * -Gc c (F i x) ∂σ i) + t) ∧
        (∀ i x, 0 ≤ W i x) ∧
        (∀ i, (∫ x in E i, W i x * -Gc c (F i x) ∂σ i) = 0) ∧
        (∀ i, (∫ x in (E i)ᶜ, W i x * tangentCost c (F i x) ∂σ i) ≤
          ν.real (farOwner key X₀ c group i)) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε (farPart u K c ξ ε β ∩ cutA u K c ξ ε) ≤ t) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε (nearPart u K c ξ ε β ∩ badA ε) ≤ t) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε ((nearPart u K c ξ ε β \ badA ε) ∩ badB ε) ≤ t) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), ((nearPart u K c ξ ε β \ badA ε) \ badB ε) ∩ out ε = ∅) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε
          ((((nearPart u K c ξ ε β \ badA ε) \ badB ε) \ out ε) \ cutA u K c ξ ε) ≤
          (1/2+ξ)*ν.real (nearOwner key X₀ c) + t) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), (((nearPart u K c ξ ε β \ badA ε) \ badB ε) \ out ε) ∩
          cutA u K c ξ ε = ∅)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      lossK u c K (cutB u K c ξ ε) / ε ≤ (1+2*ξ)*outsideGain u c K + η := by
  intro η p
  obtain ⟨β,n,g,σ,W,F,E,B,D,O,_,m,l,j,w,a3,b3,c3,d3,e3,a4,b4,c4,d4,e4⟩ :=
    pieces (η/5) (by positivity)
  have bound (i) : (∫ x, W i x * -Gc c (F i x) ∂σ i) ≤ ν.real (farOwner key X₀ c g i) := by
    obtain ⟨me,ia,ib⟩ := j i
    rw [← integral_add_compl me ia,c3,zero_add]
    exact (integral_mono ia.integrableOn ib.integrableOn
      (fun x => mul_le_mul_of_nonneg_left (tangentMajor (by linarith : 0 ≤ c) _) (b3 i x))).trans (d3 i)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  have total := (countOnce ν key X₀ c g m l).trans gain10
  have Q := mul_le_mul_of_nonneg_left ((add_le_add_left sum _).trans total)
    (show 0 ≤ 1/2+ξ by linarith)
  filter_upwards [a3,e3,a4,b4,c4,d4,e4] with ε a e b d f y z
  have ma := (trimAllowed hu.continuous hp hk.1 hk.2.1 (c-(1/2+ξ)*ε)).1.measurableSet
  change MeasurableSet (cutA u K c ξ ε) at ma
  change debit u c ε (K \ cutB u K c ξ ε) ≤ _
  rw [debitSplit hu c ε _ (farMeas u c β)]
  change debit u c ε (farPart u K c ξ ε β) + debit u c ε (nearPart u K c ξ ε β) ≤ _
  rw [debitSplit hu c ε (farPart _ _ _ _ _ _) ma,
    debitSplit hu c ε (nearPart _ _ _ _ _ _) (w ε).1,
    debitSplit hu c ε (nearPart _ _ _ _ _ _ \ B ε) (w ε).2.1,
    debitSplit hu c ε ((nearPart _ _ _ _ _ _ \ B ε) \ D ε) (w ε).2.2,
    debitSplit hu c ε (((nearPart _ _ _ _ _ _ \ B ε) \ D ε) \ O ε) ma,f,z]
  have zero : debit u c ε ∅ = 0 := by simp [debit]
  rw [zero]
  linarith only [a,e,b,d,y,Q]
#print axioms debitSplit
#print axioms farMeas
#print axioms tangentMajor
#print axioms thm5_split

theorem far3b (c κ U V a y : ℝ) :
    tangentCost c (!![c-κ*U,-κ*V; -a*U,y-a*V]) = κ*U*(y+c) := by
  change (c-(c-κ*U))*(c+(y-a*V))+(-κ*V)*(-a*U) = _
  ring
#print axioms far3b
