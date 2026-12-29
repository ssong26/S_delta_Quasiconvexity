import HCount
import HEdge
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}

theorem density10 (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (per : AffPer A v) :
    lineMass u v K c univ = ENNReal.ofReal
      (2 * ∑' i, ∫ x in fullStrip u K c i, |(fderiv ℝ (extStrip u K c i) x).det| *
        (c + (jacobian v (extStrip u K c i x)).det/c)) := by
  let M := fun i => ∫ x in fullStrip u K c i, areaMass u v K c i x
  have sm : Summable M := (massSummable hu hp hk hv hc eq).2
  have nn (i) : 0 ≤ 2 * M i := mul_nonneg (by norm_num) (integral_nonneg (areaNN hv hc u K i))
  change lineMass u v K c univ = ENNReal.ofReal (2 * ∑' i, M i)
  rw [countMass,← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg nn (sm.mul_left 2)]
  apply tsum_congr
  intro i
  have ms := (chartOnce hu hk hp).1 i
  obtain ⟨ig,j⟩ := chartFubini hu hp hk hv hc eq per i
  have k : M i = ∫ w in lineS u K c i, endSum u v K c i w := j.symm
  have good : ∀ᵐ w ∂volume.restrict (lineS u K c i), ∀ b : Bool, 0 ≤ edgeM u v K c (i,w,b) :=
    (ae_restrict_iff' ms).mpr (edgePositive hu hp hk hv hc eq per i)
  have pos : 0 ≤ᵐ[volume.restrict (lineS u K c i)] (fun w => 2 * endSum u v K c i w) := by
    filter_upwards [good] with w h
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (add_nonneg (h _) (h _)))
  rw [← lintegral_add_right' _ (edgeMeasurable hu hp hk hv hc eq i true),k,
    ← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (ig.const_mul 2) pos]
  apply lintegral_congr_ae
  filter_upwards [good] with w h
  rw [← ENNReal.ofReal_add (mul_nonneg dist_nonneg (h false)) (mul_nonneg dist_nonneg (h true))]
  unfold endSum
  congr 1
  ring
#print axioms density10

