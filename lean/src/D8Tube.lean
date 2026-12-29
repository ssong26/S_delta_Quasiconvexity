import D8Thick
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey
theorem tangTube8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {a B m g r : ℝ} (hm : 0 < m) (hg : 0 < g) (hr : 0 < r)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    {η Λ L C κ : ℝ} (he : 0 < η) (hl : 0 < Λ) (hL : 0 ≤ L) (hC : 0 < C) :
    let f := fun x => X (jacobian u x)
    ∃ M > (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ Icc a B, ∀ G ∈ Ioo (0:ℝ) δ,
      ∀ ρ : Measure Plane, IsFiniteMeasure ρ →
      ρ = (μH[1] : Measure Plane).restrict (band8 u c) →
      ∀ α : Plane → ℝ, (∀ p ∈ band8 u c, ∀ q ∈ band8 u c, α p ≤ α q + L*dist p q) →
      (∀ t > (0:ℝ), MeasurableSet (low8 α t) ∧ ρ.real (low8 α t) ≤ C*t^κ) →
      ∀ S ⊆ cell, (∀ p ∈ S, f p ≤ c ∧ c-f p ≤ G ∧ α (closest8 f c p) ≤ Λ*Real.sqrt G) →
      volume.real (⋃ p ∈ S, closedBall p (η*G)) ≤ M*G*G^(κ/2) := by
  intro f
  have hf : Continuous f := Xc.comp (jacSmooth (hs.of_le (by simp)))
  let T := closedBall (0 : Plane) 3 ∩ f ⁻¹' Icc a B
  have k : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hf)
  have sm : ∀ c ∈ Icc a B, ∀ p, |f p-c| < r → ContDiffAt ℝ 2 f p := by
    intro c hc p j
    exact levelSmoothTwo hs (by linarith [N1 c hc p j])
  obtain ⟨d,hd,t⟩ := compactTube8 (f := f) k
    (fun s i => sm _ i.2 s (by simpa using hr)) hm
    (fun s i => N2 _ i.2 s (by change |f s-f s| < r;simpa using hr))
  let D := 2/m+η
  have dp : 0 < D := by unfold D;positivity
  let A := Λ+2*D*L
  have ap : 0 < A := by unfold A;positivity
  refine ⟨16*D*C*A^κ,by positivity,min (min r 1) (min (d/D) (1/(2*D))),by positivity,?_⟩
  intro c hc G hG ρ fin len α lip length S sub reg
  have pos := hG.1
  obtain ⟨j,y⟩ := lt_min_iff.mp hG.2
  obtain ⟨l,i⟩ := lt_min_iff.mp j
  obtain ⟨n,o⟩ := lt_min_iff.mp y
  have sd : 2*D*G ≤ 1 := by linarith [(lt_div_iff₀ (by positivity : 0 < 2*D)).mp o]
  have smd : D*G < d := by linarith [(lt_div_iff₀ dp).mp n]
  have pr := thickProjection8 hs (c := c) (d := η*G) (by positivity) sd pos i.le hL dp lip sub
    (Λ := Λ) (by
      intro p b
      obtain ⟨cp,w,q⟩ := reg p b
      obtain ⟨e,k,_⟩ := distance8 hf hm (r := r) (c := c) (fun p j =>
        ⟨(sm c hc p j).differentiableAt (by norm_num),N2 c hc p j⟩) cp (w.trans_lt l)
      refine ⟨e,?_,q⟩
      unfold D
      rw [add_mul,div_mul_eq_mul_div]
      gcongr;exact k.trans (div_le_div_of_nonneg_right (by linarith) hm.le))
  let E := low8 α (A*Real.sqrt G)
  obtain ⟨me,b⟩ := length (A*Real.sqrt G) (by positivity)
  have ar := t _ ⟨by positivity,smd⟩ (⋃ p ∈ S, closedBall p (η*G)) (E ∩ band8 u c)
    (closest8 f c) (fun x u => ⟨(pr x u).1,(pr x u).1.2.1,
      show f (closest8 f c x) ∈ Icc a B by rw [show f (closest8 f c x) = c from (pr x u).1.2.2];exact hc⟩)
    (fun x u => (pr x u).2.1) (fun x u => (pr x u).2.2)
  have eq : μH[1] (E ∩ band8 u c) = ρ E := by rw [len,Measure.restrict_apply me]
  rw [eq] at ar
  have bd := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top ρ E) ENNReal.ofReal_ne_top) ar
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at bd
  refine bd.trans ((mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 16*(D*G))).trans ?_)
  rw [Real.mul_rpow ap.le (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul pos.le,
    show (1/2:ℝ)*κ = κ/2 by ring]
  exact le_of_eq (by ring)
#print axioms tangTube8
