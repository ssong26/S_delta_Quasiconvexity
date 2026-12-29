import E2All
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem classPrice8 {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    (hs : ContDiff ℝ ∞ u) {c B ε b G D : ℝ} (hc : 0 < c) (cb : c ≤ B)
    (he : 0 < ε) (hb : 0 < b) (hg : 0 < G) (hd : 0 < D)
    {N : ℕ} {ρ : Measure Plane} [IsFiniteMeasure ρ]
    (len : ρ = (μH[1] : Measure Plane).restrict (band8 u c))
    (ac : ContinuousOn (alpha8 u) (band8 u c))
    {E Y H : Set Plane} (me : MeasurableSet E) (my : MeasurableSet Y)
    (s : H ⊆ cell) (reg : ∀ p ∈ H, X (jacobian u p) ≤ c ∧ gap8 u c p ≤ b)
    (area : volume H ≤ ENNReal.ofReal (D*ε/G) * 2 * N *
      ∫⁻ p in (Y ∩ E) ∩ band8 u c, ENNReal.ofReal (alpha8 u p+b/G) ∂μH[1]) :
    debit u c ε H ≤ (4*B*D*N) *
      ∫ p in E, Y.indicator (fun p => b/G*(alpha8 u p+b/G)) p ∂ρ := by
  classical
  have bp := hc.trans_le cb
  let f := fun p => alpha8 u p+b/G
  have pos (p) : 0 ≤ f p := add_nonneg (abs_nonneg _) (by positivity)
  have ms := my.inter me
  have kp : IsCompact (band8 u c) := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (Xc.comp (jacSmooth (hs.of_le (by simp)))) continuous_const)
  have co : ContinuousOn f (band8 u c) := ac.add continuousOn_const
  obtain ⟨L,hL⟩ := kp.exists_bound_of_continuousOn co
  have ig : Integrable f ρ := by
    have j : ∀ᵐ p ∂ρ, p ∈ band8 u c := by rw [len];exact ae_restrict_mem kp.measurableSet
    have mf := co.measurable_piecewise (continuousOn_const (c := (0:ℝ))) kp.measurableSet
    have af : AEStronglyMeasurable f ρ := mf.aestronglyMeasurable.congr
      (j.mono fun p h => piecewise_eq_of_mem _ _ _ h)
    exact Integrable.of_bound af L (j.mono hL)
  have v := ofReal_integral_eq_lintegral_ofReal
    (ig.integrableOn (s := Y ∩ E)) (ae_of_all _ pos)
  have ar : volume H ≤ ENNReal.ofReal (D*ε/G) * 2 * N *
      ENNReal.ofReal (∫ p in Y ∩ E, f p ∂ρ) := by
    rw [v,len,Measure.restrict_restrict ms]
    exact area
  have fin : ENNReal.ofReal (D*ε/G) * 2 * N *
      ENNReal.ofReal (∫ p in Y ∩ E, f p ∂ρ) ≠ ⊤ := by finiteness
  have l := ENNReal.toReal_mono fin ar
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (by positivity),ENNReal.toReal_ofReal (integral_nonneg pos),ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat] at l
  refine (layer8 hu hs hc cb he hb.le s (fun p i => (reg p i).1)
    (fun p i => (reg p i).2)).trans ?_
  rw [setIntegral_indicator my,inter_comm E Y,integral_const_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l (by positivity :
    0 ≤ 2*B*b)) he.le).trans ?_
  exact le_of_eq (by unfold f;field_simp;ring)
#print axioms classPrice8
