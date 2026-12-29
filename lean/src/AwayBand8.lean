import AwayLength8
import E1Stage
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 2000000 in
theorem awayBand8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {a B m : ℝ} (hm : 0 < m)
    (N1 : ∀ c ∈ Icc a B, ∀ s ∈ band8 u c, |Y (jacobian u s)| < c)
    (N2 : ∀ c ∈ Icc a B, ∀ s ∈ band8 u c,
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) s‖) :
    ∃ k > (0:ℝ), ∀ c ∈ Icc a B, ∀ s ∈ band8 u c, ∀ {K : Set Plane} {ε β : ℝ}, 0 < ε → ε < c →
    ∀ z ∈ pairs8 u c ε β K, ∀ e, projection8 e false z.1 s →
    dist e (rayDir z.1 z.2) ≤ alpha8 u s/10 →
    dist z.1 s ≤ k*alpha8 u s → 4*ε < gap8 u c z.1 →
    |gap8 u c z.1-psi8 u s*dist z.1 s| ≤ psi8 u s*dist z.1 s/10 →
    k*alpha8 u s < dist z.1 z.2 ∧
    ∀ r ∈ Ioo 0 (k*alpha8 u s), psi8 u s*r/2 ≤ gap8 u c (z.1-r • rayDir z.1 z.2) := by
  let f := fun x => X (jacobian u x)
  have hf : Continuous f := Xc.comp (jacSmooth (hs.of_le (by simp)))
  let T := closedBall (0 : Plane) 3 ∩ f ⁻¹' Icc a B
  have compact : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hf)
  have smooth : ∀ p ∈ T, ContDiffAt ℝ 2 f p :=
    fun p i => levelSmoothTwo hs (N1 (f p) i.2 p ⟨i.1,rfl⟩)
  obtain ⟨δ,hd,M,hM,quad⟩ := quadraticError compact smooth
  let k := min (δ/2) (m/(20*M))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,hk,?_⟩
  intro c hc s hs₀ K ε β pos he z hz e proj angle short thin err
  have eq : f s = c := hs₀.2
  have mem : s ∈ T := ⟨hs₀.1,show f s ∈ Icc a B by rwa [eq]⟩
  have h := N2 c hc s hs₀
  have scale := psiScale8 (u := u) s (hm.trans_le h)
  have unit : ‖topRay8 u s‖ ≤ 1 := by
    unfold topRay8
    split
    · next e => exact e.choose_spec.1.le
    · simp
  have le : psi8 u s ≤ ‖fderiv ℝ f s‖ :=
    (show |fderiv ℝ f s (topRay8 u s)| ≤ _ from ((fderiv ℝ f s).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) unit))
  have al : alpha8 u s ≤ 1 := by
    apply le_of_mul_le_mul_left _ (hm.trans_le h)
    rw [← scale,mul_one]
    exact le
  have n : z.1 ≠ s := by
    intro i
    have l := (abs_le.mp err).2
    rw [i,dist_self,mul_zero,sub_zero,zero_div] at l
    rw [i] at thin
    linarith
  have dp := dist_pos.mpr n
  have ap := pos_of_mul_pos_right (dp.trans_le short) hk.le
  have wp : 0 < psi8 u s := by rw [scale];exact mul_pos (hm.trans_le h) ap
  have angle' : ‖fderiv ℝ f s‖*dist e (rayDir z.1 z.2) ≤ psi8 u s/10 := by
    rw [scale]
    exact (mul_le_mul_of_nonneg_left angle (norm_nonneg _)).trans_eq (by ring)
  have close : dist z.1 s + k*alpha8 u s ≤ δ := by
    have l : k ≤ δ/2 := min_le_left _ _
    nlinarith
  have small : M*(dist z.1 s+k*alpha8 u s) ≤ psi8 u s/10 := by
    have l : k ≤ m/(20*M) := min_le_right _ _
    have v := (le_div_iff₀ (by positivity : 0 < 20*M)).mp l
    rw [scale]
    nlinarith only [mul_le_mul_of_nonneg_left short hM.le,mul_le_mul_of_nonneg_right v ap.le,
      mul_le_mul_of_nonneg_right h ap.le]
  have pe : z.1 = s+(-dist z.1 s) • e := by simpa [projection8] using proj
  refine ⟨awayLength8 hs he hz hM wp dp pe f (fun _ => rfl) eq (quad s mem) err thin
    angle' close small,?_⟩
  intro r hr
  have er : |f s-f z.1-psi8 u s*dist z.1 s| ≤ psi8 u s*dist z.1 s/10 := by rw [eq];exact err
  have a := awayGap8 hM wp dp hr.1.le pe (rayUnit (pair8Nonzero he hz).1)
    (quad s mem) er angle' (by linarith [hr.2]) (by nlinarith [hr.2])
  rw [eq] at a
  change _ ≤ c-f _
  linarith [mul_pos wp dp]
#print axioms awayBand8
