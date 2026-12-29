import MNear
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
set_option maxHeartbeats 2000000 in
/-- Theorem 5 (sections 10 to 13) without open hypotheses -/
theorem thm5_full {u v : Plane → Plane} {k : NNReal} {A : Mat} {K : Set Plane}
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
    (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    (∀ i, MeasurableSet (lineS u K c i)) ∧
    InjOn (direction ∘ bothEnds (lineMark u K c)) (activeEnds (lineS u K c)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      lossK u c K (cutB u K c ξ ε) / ε ≤ (1+2*ξ)*outsideGain u c K + η := by
  have ms := (chartOnce hu.continuous hk hp).1
  have one (t : ℝ) := fun ht : 0 < t => nearAll hu smoothU strictA.le hp hc hk N1 N2 N3 reg hv per eq hξ hξ' ms ht
  classical
  let β := fun t => if h : 0 < t then (one t h).choose else 1
  have e (t) (h : 0 < t) : β t = (one t h).choose := dif_pos h
  have pos (t) (h : 0 < t) : 0 < β t := by rw [e t h];exact (one t h).choose_spec.1
  let B := fun t => if h : 0 < t then (one t h).choose_spec.2.choose else fun _ => ∅
  let D := fun t => if h : 0 < t then (one t h).choose_spec.2.choose_spec.choose else fun _ => ∅
  have key (t) (h : 0 < t) := (one t h).choose_spec.2.choose_spec.choose_spec
  have eB (t) (h : 0 < t) : B t = (one t h).choose_spec.2.choose := dif_pos h
  have eD (t) (h : 0 < t) : D t = (one t h).choose_spec.2.choose_spec.choose := dif_pos h
  refine concrete_reduction hu smoothU strictA hp hc hk optimal levelNull N1 N2 N3 reg hv per eq
    hξ hξ' (fun t => Real.log (β t)) B D ?_ ?_ ?_ ?_
  · intro t ht
    rw [Real.exp_log (pos t ht),eB t ht,e t ht]
    exact (key t ht).1
  · intro t ht
    rw [Real.exp_log (pos t ht),eB t ht,eD t ht,e t ht]
    exact (key t ht).2.1
  · intro t ht
    rw [Real.exp_log (pos t ht),eB t ht,eD t ht,e t ht]
    obtain ⟨ρ,len,α,I,p,d,⟨c1,c2,c3,c4,c5,c6,c7,c8⟩,z⟩ := (key t ht).2.2.1
    exact ⟨ρ,len,α,I,p,d,c1,c2,c3,c4,c5,c6,c7,c8,z.mono fun ε h => h _⟩
  · intro t ht
    rw [Real.exp_log (pos t ht),eB t ht,eD t ht,e t ht]
    refine ⟨1,0,0,0,fun _ => 0,one_pos,by simpa using hξ,by simpa using hξ,tendsto_const_nhds,?_⟩
    filter_upwards [(key t ht).2.2.2] with ε h x mx q mq sl
    exact (h _ x mx q mq sl).elim
#print axioms thm5_full
