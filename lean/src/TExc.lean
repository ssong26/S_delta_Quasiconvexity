import TSplit
import EBlocks
import EChord
import Mathlib.Topology.Compactness.Lindelof
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ}

theorem blockExceptional (hu : ContDiff ℝ 1 u) (hv : LipschitzWith c.toNNReal v)
    (hc : 0 < c) (eq : EqOn v u K) :
    {p ∈ cell ∩ K | X (jacobian u p) < c ∧ ∃ S ∈ blocks v c, p ∈ S}.Countable := by
  let D := fun S : Set Plane => {p ∈ cell ∩ K | X (jacobian u p) < c ∧ p ∈ S}
  have ct (S) (hS : S ∈ blocks v c) : (D S).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro p m
    let β := c-X (jacobian u p)
    have hb : 0 < β := sub_pos.mpr m.2.1
    obtain ⟨r,hr,h⟩ := uniformChord hu hb
    refine ⟨ball p r,isOpen_ball,Set.ext fun q => ?_⟩
    constructor
    · rintro ⟨hq,b⟩
      by_contra ne
      have l := h p m.1.1 c (by unfold β;linarith) q (mem_ball.mp hq).le
      have w := hS.1.prop q b.2.2 p m.2.2
      unfold deficit at w
      rw [eq b.1.2,eq m.1.2,← mul_pow] at w
      have pos := dist_pos.mpr (show q ≠ p from ne)
      have t : dist (u q) (u p) < c*dist q p := by nlinarith
      nlinarith [dist_nonneg (x := u q) (y := u p)]
    · rintro rfl
      exact ⟨mem_ball_self hr,m⟩
  apply ((blocksCountable hv hc.le).biUnion ct).mono
  rintro p ⟨a,b,S,h,m⟩
  exact mem_iUnion₂.mpr ⟨S,h,a,b,m⟩

theorem clearRay (hu : ContDiff ℝ 1 u) (hk : allowed u c K) (hc : 0 < c)
    {p q e d : Plane} (m : p ∈ cell) (hq : q ∈ K) (ne : q ≠ p)
    (tight : slack u c p q = 0) (low : X (jacobian u p) < c)
    (he : ‖e‖ = 1) (hd : ‖d‖ = 1) (eq : p + dist q p • d = q)
    (net : dist d e < (c-X (jacobian u p))/(4*c)) :
    ∃ r > 0, ∀ t : ℝ, 0 < t → t ≤ r → p+t • e ∉ K := by
  let β := c-X (jacobian u p)
  have hb : 0 < β := sub_pos.mpr low
  obtain ⟨r,hr,h⟩ := uniformChord hu hb
  have pos := dist_pos.mpr ne
  refine ⟨min r (dist q p),lt_min hr pos,fun t ht le => ?_⟩
  let ε := t*β/(4*dist q p)
  have ep : 0 < ε := by unfold ε;positivity
  have b : c*dist p q - dist (u p) (u q) < ε*dist p q :=
    tight.trans_lt (mul_pos ep (dist_pos.mpr ne.symm))
  apply directionalGap hk hq le_rfl b hc le_rfl hb ep hd eq net ht.le (le_min_iff.mp le).2
  · apply le_of_eq
    unfold ε
    field_simp
  have a : dist (p+t • e) p = t := by
    rw [dist_self_add_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos ht]
  simpa only [a] using h p m c (by unfold β;linarith) _ (a.le.trans (le_min_iff.mp le).1)
#print axioms blockExceptional
#print axioms clearRay
