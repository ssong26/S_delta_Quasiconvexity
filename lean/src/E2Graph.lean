import E2Domain
import E2Normal
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem graphDom8 {σ : ℝ → Plane} (mσ : Measurable σ) {W : Set ℝ}
    {S : Set Plane} (i : Fin 2) (a : ∀ t ∈ W, σ t ∈ S ∧ σ t i = t) :
    Measure.map σ (volume.restrict W) ≤ (μH[1] : Measure Plane).restrict S := by
  let l := fun x : Plane => x i
  have lip : LipschitzWith 1 l := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    exact PiLp.norm_apply_le (x-y) i
  apply Measure.le_iff.mpr
  intro T m
  rw [Measure.map_apply mσ m,Measure.restrict_apply m,Measure.restrict_apply (m.preimage mσ)]
  have sub : σ ⁻¹' T ∩ W ⊆ l '' (T ∩ S) := fun t h => ⟨σ t,⟨h.1,(a t h.2).1⟩,(a t h.2).2⟩
  refine (measure_mono sub).trans ?_
  simpa [hausdorffMeasure_real] using lip.hausdorffMeasure_image_le
    (show (0:ℝ) ≤ 1 by norm_num) (T ∩ S)

theorem fixedPatch8 {σ : ℝ → Plane} (mσ : Measurable σ)
    {K : Set Plane} (hk : IsClosed K) {e : Plane}
    {W : Set ℝ} (mw : MeasurableSet W) {S H : Set Plane} {i : Fin 2}
    {α : Plane → ℝ} (ma : Measurable α)
    {m η G b R ε : ℝ} (hm : 0 < m) (he : 0 < η)
    (hg : 0 < G) (hb : 0 < b) (hr : 0 < R) (hε : 0 < ε)
    (data : ∀ t ∈ W, σ t ∈ S ∧ σ t i = t ∧
      DifferentiableAt ℝ σ t ∧ ‖deriv σ t‖ ≤ 2 ∧ 0 < α (σ t) ∧
      ∃ n : Plane, ‖n‖ = 1 ∧ ⟪n,deriv σ t⟫ = 0 ∧ |⟪n,e⟫| ≤ 2*α (σ t))
    (cover : ∀ p ∈ H, ∃ t ∈ W, ∃ x : ℝ, p = σ t+x • e ∧ |x| ≤ 2*b/(m*α (σ t)) ∧
      p ∈ K ∧ ∀ z ∈ Icc (4*ε*R/G) (η*G), p-z • e ∉ K) :
    volume H ≤ ENNReal.ofReal (16*R*(1+4/(m*η))*ε/G) * 2 *
      ∫⁻ p in S, ENNReal.ofReal (α p+b/G) ∂μH[1] := by
  let D := fun t => 2*b/(m*α (σ t))
  let V := fiberDomain8 σ e W D K (4*ε*R/G) (η*G)
  have mv : MeasurableSet V := fiberMeas8 mσ e mw (by unfold D;fun_prop) hk _ _
  have a : H ⊆ rayMap σ (fun _ => e) '' V := by
    intro p j
    obtain ⟨t,l,x,rfl,h,k,v⟩ := cover p j
    exact ⟨pair t x,⟨l,h,k,v⟩,rfl⟩
  have ga := ma.comp mσ
  have hd (t) (j : t ∈ W) : 0 ≤ D t := by
    have := (data t j).2.2.2.2.1
    unfold D;positivity
  refine (fixedChart8 (K := K) mv a ga mw (by positivity : 0 < η*G)
    (by positivity : 0 < 4*ε*R/G) hd (fun x j => ⟨j.1,
      (data _ j.1).2.2.1,(data _ j.1).2.2.2.2.2,j.2⟩)).trans ?_
  let g := fun p => ENNReal.ofReal (α p+b/G)
  have mg : Measurable g := by unfold g;fun_prop
  have h := lintegral_mono' (graphDom8 mσ (W := W) (S := S) i
    (fun t j => ⟨(data t j).1,(data t j).2.1⟩)) (le_refl g)
  rw [lintegral_map mg mσ] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h zero_le)
  rw [← lintegral_const_mul _ (show Measurable (fun a => g (σ a)) from mg.comp mσ)]
  apply setLIntegral_mono' mw
  intro t j
  have p := (data t j).2.2.2.2.1
  refine (fiberScale8 hm he hg hb hr hε p (norm_nonneg (deriv σ t))).trans ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ α (σ t)+b/G by positivity),mul_assoc _ 2, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show ENNReal.ofReal ‖deriv σ t‖ ≤ 2 by simpa using ENNReal.ofReal_le_ofReal (data t j).2.2.2.1) zero_le) zero_le
#print axioms graphDom8
#print axioms fixedPatch8
