import A8Band
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem bandCost8 {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    (hs : ContDiff ℝ ∞ u) {c B m w ε : ℝ} (hc : 0 < c) (hb : c ≤ B)
    (hm : 0 < m) (hw : 0 < w) (he : 0 < ε)
    {ρ : Measure Plane} [IsFiniteMeasure ρ]
    (len : ρ = (μH[1] : Measure Plane).restrict (band8 u c))
    {E H : Set Plane} (me : MeasurableSet E) (s : H ⊆ cell)
    (reg : ∀ p ∈ H, X (jacobian u p) ≤ c ∧ gap8 u c p ≤ w)
    (area : volume H ≤ μH[1] (E ∩ band8 u c) * ENNReal.ofReal (16*(2*w/m))) :
    debit u c ε H ≤ (64*B/m)*ρ.real E*(w^2/ε) := by
  have a : μH[1] (E ∩ band8 u c) = ρ E := by rw [len,Measure.restrict_apply me]
  rw [a] at area
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top ρ E)
    ENNReal.ofReal_ne_top) area
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  refine (layer8 hu hs hc hb he hw.le s (fun p i => (reg p i).1)
    (fun p i => (reg p i).2)).trans ?_
  have bp := hc.trans_le hb
  unfold Measure.real
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (show 0 ≤ 2*B*w by positivity)) he.le).trans ?_
  exact le_of_eq (by ring)
#print axioms bandCost8
