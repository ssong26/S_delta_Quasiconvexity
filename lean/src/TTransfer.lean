import TMeasure
import TNear
open MeasureTheory Set Filter Topology
noncomputable section
namespace Morrey
def chartBase (S : ℕ → Set ℝ) (L : ℕ → ℝ → Mark) : Measure EndIndex :=
  (Measure.count.prod ((volume : Measure ℝ).prod Measure.count)).restrict
    (activeEnds (firstChart S L))

theorem endpointTransfer {S : ℕ → Set ℝ} {L : ℕ → ℝ → Mark} {m : EndIndex → ℝ}
    [IsFiniteMeasure (endWeight S L m)] {I : Set EndIndex} (hi : MeasurableSet I)
    {σ : Measure Plane} {f : Plane → ℝ} (hf : Measurable f) (int : Integrable f σ)
    {p : EndIndex → Plane} {d : EndIndex → ℝ} (mp : Measurable p) (md : Measurable d)
    (area : σ ≤ Measure.map p (((chartBase S L).restrict I).withDensity
      (fun z => ENNReal.ofReal (d z))))
    (pointwise : ∀ᵐ z ∂(chartBase S L).restrict I, 0 ≤ d z ∧
      f (p z)*d z ≤ ‖(bothEnds L z).2‖*m z) :
    (∫ x, f x ∂σ) ≤ (endWeight S L m).real I := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part int]
  apply (sub_le_self _ ENNReal.toReal_nonneg).trans
  apply ENNReal.toReal_mono (measure_ne_top (endWeight S L m) I)
  apply (lintegral_mono' area (le_refl (fun x => ENNReal.ofReal (f x)))).trans
  rw [lintegral_map hf.ennreal_ofReal mp,
    lintegral_withDensity_eq_lintegral_mul _ md.ennreal_ofReal (show Measurable (fun a => ENNReal.ofReal (f (p a))) from hf.ennreal_ofReal.comp mp)]
  unfold endWeight
  rw [withDensity_apply _ hi]
  apply lintegral_mono_ae
  filter_upwards [pointwise] with z h
  change ENNReal.ofReal (d z)*ENNReal.ofReal (f (p z)) ≤ _
  rw [← ENNReal.ofReal_mul h.1,mul_comm]
  exact ENNReal.ofReal_le_ofReal h.2

theorem farTransfer {S : ℕ → Set ℝ} {L : ℕ → ℝ → Mark} {m : EndIndex → ℝ}
    [IsFiniteMeasure (endWeight S L m)] {I : Set EndIndex} (hi : MeasurableSet I)
    {σ : Measure Plane} {W : Plane → ℝ} {F : Plane → Mat} {c : ℝ}
    (hf : Measurable (fun x => W x*tangentCost c (F x)))
    (int : Integrable (fun x => W x*tangentCost c (F x)) σ)
    {p : EndIndex → Plane} {d : EndIndex → ℝ} (mp : Measurable p) (md : Measurable d)
    (area : σ ≤ Measure.map p (((chartBase S L).restrict I).withDensity
      (fun z => ENNReal.ofReal (d z))))
    (jac : ∀ᵐ z ∂(chartBase S L).restrict I, 0 ≤ d z ∧
      ∃ κ U y J J' len : ℝ, 0 < κ ∧ W (p z) = len/κ ∧
        tangentCost c (F (p z)) = κ*U*(y+c) ∧ U*d z = J ∧ y*J = J' ∧
        m z = c*J+J' ∧ 0 ≤ m z ∧ len ≤ ‖(bothEnds L z).2‖) :
    (∫ x, W x*tangentCost c (F x) ∂σ) ≤ (endWeight S L m).real I := by
  apply endpointTransfer hi hf int mp md area
  filter_upwards [jac] with z h
  obtain ⟨a,κ,U,y,J,J',len,k,w,b,j,l,e,g,t⟩ := h
  exact ⟨a,(far3dPoint _ b k w j l).le.trans (by rw [← e];exact mul_le_mul_of_nonneg_right t g)⟩
#print axioms endpointTransfer
#print axioms farTransfer

