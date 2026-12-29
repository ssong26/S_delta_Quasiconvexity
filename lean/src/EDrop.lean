import ELeft
open Filter Topology Set MeasureTheory
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {k : NNReal} {A : Mat} {c ε : ℝ} {K T : Set Plane}
def cutB (u : Plane → Plane) (K : Set Plane) (c ξ ε : ℝ) :=
  trimK u (trimK u K (c-(1/2+ξ)*ε)) (c-ε)
def lossK (u : Plane → Plane) (c : ℝ) (K T : Set Plane) :=
  ∫ x in K \ T, -Gc c (jacobian u x) ∂μ
def outsideGain (u : Plane → Plane) (c : ℝ) (K : Set Plane) :=
  ∫ x in Kᶜ, c + (jacobian u x).det / c ∂μ
theorem cutAllowed (hu : Continuous u) (hp : AffPer A u)
    (hk : allowed u c K) (ξ ε : ℝ) : allowed u (c-ε) (cutB u K c ξ ε) := by
  have h := trimAllowed hu hp hk.1 hk.2.1 (c-(1/2+ξ)*ε)
  exact trimAllowed hu hp h.1 h.2.1 _
theorem cutSub (ξ ε : ℝ) : cutB u K c ξ ε ⊆ K := fun _ h => h.1.1
theorem cutRelease {ξ : ℝ} (hξ : ξ < 1/2) (he : 0 < ε) :
    K \ cutB u K c ξ ε ⊆ released u K c ε := by
  rintro p ⟨h,l⟩
  refine ⟨h,fun m => l ⟨⟨h,fun q hq => ?_⟩,fun q hq => m.2 q hq.1⟩⟩
  exact (m.2 _ hq).trans (mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg)
theorem outsideSame {v : Plane → Plane} {l : NNReal} (hu : LipschitzWith k u)
    (hv : LipschitzWith l v) (hp : AffPer A u) (hq : AffPer A v) (hK : IsClosed K)
    (eq : EqOn v u K) : outsideGain u c K = outsideGain v c K := by
  have iu := plusI (integrable_const (μ := μ) c) ((detInt hu).div_const c)
  have iv := plusI (integrable_const (μ := μ) c) ((detInt hv).div_const c)
  have e : (∫ x in K, c + (jacobian u x).det / c ∂μ) =
      ∫ x in K, c + (jacobian v x).det / c ∂μ := by
    apply setIntegral_congr_ae hK.measurableSet
    filter_upwards [jacAgree hu hv] with x h hx
    rw [h (eq hx)]
  have a := integral_add_compl hK.measurableSet iu
  have b := integral_add_compl hK.measurableSet iv
  rw [integral_add (integrable_const _) ((detInt hu).div_const _),integral_div,detAffine A hu hp,e] at a
  rw [integral_add (integrable_const _) ((detInt hv).div_const _),integral_div,detAffine A hv hq] at b
  exact add_left_cancel (a.trans b.symm)
theorem dropEstimate (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (he : 0 < ε) (ht : allowed u (c-ε) T)
    (sub : T ⊆ K) :
    (1-ε/c)*score u c K + ε*outsideGain u c K - lossK u c K T - ε^2 ≤ bestH u (c-ε) := by
  let g := fun x => Kᶜ.indicator (fun y => c + (jacobian u y).det/c) x
  let L := fun x => (K \ T).indicator (fun y => -Gc c (jacobian u y)) x
  have mg := hk.1.measurableSet.compl
  have ml := hk.1.measurableSet.diff ht.1.measurableSet
  have ig : Integrable g μ := (plusI (integrable_const c) ((detInt hu).div_const c)).indicator mg
  have il : Integrable L μ := (gcInt c hu).neg.indicator ml
  have i := (payI hu hk).const_mul (1-ε/c)
  have j := ig.const_mul ε
  have h := minusI (plusI i j) il
  have w : (fun x => (1-ε/c)*payoff u c K x + ε*g x - L x - ε^2) ≤ᵐ[μ] payoff u (c-ε) T := by
    filter_upwards [onK hu ha hp hc hk] with x hx
    unfold payoff g L
    by_cases m : x ∈ K
    · rw [indicator_of_notMem (notMem_compl_iff.mpr m),indicator_of_notMem (notMem_compl_iff.mpr m)]
      by_cases t : x ∈ T
      · rw [indicator_of_notMem (show x ∉ K \ T from fun e => e.2 t),
          indicator_of_notMem (notMem_compl_iff.mpr t)]
        nlinarith [sq_nonneg ε]
      rw [indicator_of_mem (show x ∈ K \ T from ⟨m,t⟩),indicator_of_mem (mem_compl t)]
      have a := hx m
      unfold X at a
      unfold Gc
      nlinarith [mul_nonneg he.le (show 0 ≤ c-R (jacobian u x) by linarith [(nn (jacobian u x)).1])]
    rw [indicator_of_mem (mem_compl m),indicator_of_mem (mem_compl m),
      indicator_of_notMem (show x ∉ K \ T from fun e => m e.1),indicator_of_mem (mem_compl (mt (@sub x) m))]
    unfold Gc
    apply le_of_eq
    have : c ≠ 0 := by linarith
    field_simp
    ring
  have a := integral_mono_ae (minusI h (integrable_const _)) (payI hu ht) w
  rw [integral_sub h (integrable_const _),mass,integral_sub (plusI i j) il,integral_add i j,
    integral_const_mul,integral_const_mul,payEq hk,payEq ht] at a
  unfold g L at a
  rw [integral_indicator mg,integral_indicator ml] at a
  exact a.trans (le_csSup (scoreBound hu _) ⟨_,ht,rfl⟩)
#print axioms cutAllowed
#print axioms cutSub
#print axioms cutRelease
#print axioms outsideSame
#print axioms dropEstimate
