import A8Cost
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem thinCost8 {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    (hs : ContDiff ℝ ∞ u) {a B m g r C₀ : ℝ} (ha : 1 < a)
    (hm : 0 < m) (hg : 0 < g) (hr : 0 < r) (h₀ : 0 < C₀)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    (ρ : ℝ → Measure Plane) [∀ c, IsFiniteMeasure (ρ c)]
    (len : ∀ c ∈ Icc a B, ρ c = (μH[1] : Measure Plane).restrict (band8 u c)) :
    let near := closest8 (fun x => X (jacobian u x))
    ∃ δ > (0:ℝ), ∀ c ∈ Icc a B, ∀ K : Set Plane, (∀ p ∈ K, X (jacobian u p) ≤ c) →
      ∀ ε ∈ Ioo (0:ℝ) δ, ∀ β : ℝ,
      let U := drop8 u c ε β K
      let Z := thin8 u c ε C₀
      (∀ p ∈ U ∩ Z, X (jacobian u (near c p)) = c) ∧
      (∀ H ⊆ U, H ⊆ {p | gap8 u c p ≤ 4*ε} →
        debit u c ε H ≤ (64*B/m)*(ρ c).real univ*16*ε) ∧
      (∀ E : Set Plane, MeasurableSet E → ∀ H ⊆ U ∩ Z, MapsTo (near c) H E →
        debit u c ε H ≤ (64*B/m)*C₀^2*(ρ c).real E) := by
  intro near
  obtain ⟨d,hd,area⟩ := bandArea8 hs hm hg hr N1 N2
  refine ⟨min (d/4) ((d/C₀)^2),by positivity,?_⟩
  intro c hc K reg ε he β U Z
  have ep := he.1
  have cp : 0 < c := by linarith [hc.1]
  have j := lt_min_iff.mp he.2
  have l : C₀*Real.sqrt ε ∈ Ioo (0:ℝ) d := by
    refine ⟨by positivity,?_⟩
    rw [mul_comm,← lt_div_iff₀ h₀]
    exact (Real.sqrt_lt (by positivity) (by positivity)).mpr j.2
  have w : 4*ε ∈ Ioo (0:ℝ) d := ⟨by positivity,by linarith [j.1]⟩
  refine ⟨fun p i => (area c hc _ l).1 p i.1.2 (reg p i.1.1.1.1) i.2,?_,?_⟩
  · intro H s t
    have sub : H ⊆ cell := fun _ i => (s i).2
    have h : ∀ p ∈ H, X (jacobian u p) ≤ c ∧ gap8 u c p ≤ 4*ε :=
      fun p i => ⟨reg p (s i).1.1.1,t i⟩
    refine (bandCost8 hu hs cp hc.2 hm w.1 ep (len c hc) MeasurableSet.univ sub h
      ((area c hc _ w).2 H sub h univ (mapsTo_univ _ _))).trans ?_
    exact le_of_eq (by field_simp;ring)
  · intro E me H s t
    have sub : H ⊆ cell := fun _ i => (s i).1.2
    have h : ∀ p ∈ H, X (jacobian u p) ≤ c ∧ gap8 u c p ≤ C₀*Real.sqrt ε :=
      fun p i => ⟨reg p (s i).1.1.1.1,(s i).2⟩
    refine (bandCost8 hu hs cp hc.2 hm l.1 ep (len c hc) me sub h
      ((area c hc _ l).2 H sub h E t)).trans ?_
    rw [mul_pow,Real.sq_sqrt ep.le,mul_div_cancel_right₀ _ ep.ne']
    exact le_of_eq (by ring)
#print axioms thinCost8
