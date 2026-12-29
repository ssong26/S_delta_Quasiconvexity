import E13
import Mathlib.Analysis.Convex.Join
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
def deficit (v : Plane → Plane) (c : ℝ) (x y : Plane) :=
  c^2 * dist x y ^ 2 - dist (v x) (v y) ^ 2
variable {v : Plane → Plane} {c : ℝ} {x y z : Plane}
theorem deficitSym (x y : Plane) : deficit v c x y = deficit v c y x := by
  unfold deficit;rw [dist_comm x,dist_comm (v x)]
theorem deficitNN (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c) (x y : Plane) :
    0 ≤ deficit v c x y := by
  have h := hv.dist_le_mul x y
  rw [Real.coe_toNNReal _ hc] at h
  unfold deficit
  rw [← mul_pow]
  exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg h _)
theorem mixSq (x y q : Plane) (a b : ℝ) (e : a+b=1) :
    dist (a • x+b • y) q ^ 2 =
    a * dist x q ^ 2 + b * dist y q ^ 2 - a*b*dist x y ^ 2 := by
  rw [show b = 1-a by linarith]
  simp only [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm y x]
  ring
theorem mixTight (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c)
    (h : deficit v c x y = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    v (a • x+b • y) = a • v x + b • v y := by
  let p := a • x+b • y
  have l := mul_nonneg ha (deficitNN hv hc x p)
  have r := mul_nonneg hb (deficitNN hv hc y p)
  unfold deficit at h l r
  have f := mixSq x y p a b e
  change dist p p ^ 2 = _ at f
  rw [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at f
  have g := mixSq (v x) (v y) (v p) a b e
  apply Eq.symm
  apply dist_le_zero.mp
  change dist _ (v p) ≤ 0
  have j : dist (a • v x+b • v y) (v p) ^ 2 ≤ 0 := by
    rw [g]
    nlinarith only [l,r,mul_eq_zero_of_left h (a*b),mul_eq_zero_of_left f.symm (c^2)]
  nlinarith
theorem deficitMix (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c)
    (h : deficit v c x y = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) (q) :
    deficit v c (a • x+b • y) q = a*deficit v c x q + b*deficit v c y q := by
  unfold deficit at *
  rw [mixTight hv hc h ha hb e,mixSq _ _ _ _ _ e,mixSq _ _ _ _ _ e]
  linear_combination -a*b*h


theorem extendTight (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c)
    (h : deficit v c x y = 0) (hz : z ∈ segment ℝ x y) (q : Plane)
    (l : deficit v c x q = 0) (r : deficit v c y q = 0) : deficit v c z q = 0 := by
  obtain ⟨a,b,ha,hb,e,rfl⟩ := hz
  rw [deficitMix hv hc h ha hb e,l,r];ring

theorem segmentTight (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c)
    (h : deficit v c x y = 0) (p) (hp : p ∈ segment ℝ x y)
    (q) (hq : q ∈ segment ℝ x y) : deficit v c p q = 0 := by
  apply extendTight hv hc h hp
  · rw [deficitSym]
    exact extendTight hv hc h hq _ (by simp [deficit]) ((deficitSym _ _).trans h)
  · rw [deficitSym]
    exact extendTight hv hc h hq _ h (by simp [deficit])

set_option maxHeartbeats 600000 in
theorem lemma9 (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c)
    {s t : Plane} (h : deficit v c x y = 0) (g : deficit v c s t = 0)
    (hz : z ∈ openSegment ℝ x y) (hz' : z ∈ segment ℝ s t) :
    let C := convexHull ℝ (segment ℝ x y ∪ segment ℝ s t)
    (∀ p ∈ C, ∀ q ∈ C, dist (v p) (v q) = c * dist p q) ∧
    (∀ p ∈ C, ∀ q ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      v (a • p+b • q) = a • v p+b • v q) := by
  intro C
  let P := segment ℝ x y
  let Q := segment ℝ s t
  have cross (p) (hp : p ∈ P) (q) (hq : q ∈ Q) : deficit v c p q = 0 := by
    have k := segmentTight hv hc g z hz' q hq
    obtain ⟨a,b,ha,hb,e,rfl⟩ := hz
    rw [deficitMix hv hc h ha.le hb.le e] at k
    apply extendTight hv hc h hp
    · nlinarith [deficitNN hv hc x q,mul_nonneg hb.le (deficitNN hv hc y q)]
    · nlinarith [deficitNN hv hc y q,mul_nonneg ha.le (deficitNN hv hc x q)]
  have mem (p) (m : p ∈ C) : ∃ a ∈ P, ∃ b ∈ Q, p ∈ segment ℝ a b := by
    unfold C at m
    rw [(convex_segment (𝕜 := ℝ) x y).convexHull_union (convex_segment (𝕜 := ℝ) s t)
      ⟨x,left_mem_segment ℝ _ _⟩ ⟨s,left_mem_segment ℝ _ _⟩] at m
    exact mem_convexJoin.mp m
  have ext (p) (m : p ∈ C) (q) (mq : q ∈ P ∪ Q) : deficit v c p q = 0 := by
    obtain ⟨a,ha,b,hb,l⟩ := mem p m
    apply extendTight hv hc (cross _ ha _ hb) l
    · exact mq.elim (segmentTight hv hc h a ha q) (cross a ha q)
    · exact mq.elim (fun w => (deficitSym _ _).trans (cross q w b hb)) (segmentTight hv hc g b hb q)
  have zero (p) (m : p ∈ C) (q) (n : q ∈ C) : deficit v c p q = 0 := by
    obtain ⟨a,ha,b,hb,l⟩ := mem p m
    apply extendTight hv hc (cross _ ha _ hb) l
    · exact (deficitSym _ _).trans (ext q n a (Or.inl ha))
    · exact (deficitSym _ _).trans (ext q n b (Or.inr hb))
  refine ⟨?_,fun p m q n _ _ a b e => mixTight hv hc (zero p m q n) a b e⟩
  intro p m q n
  have e := zero p m q n
  unfold deficit at e
  rw [← mul_pow] at e
  nlinarith [dist_nonneg (x := v p) (y := v q),mul_nonneg hc (dist_nonneg (x := p) (y := q))]
#print axioms deficitSym
#print axioms deficitNN
#print axioms mixSq
#print axioms mixTight
#print axioms deficitMix
#print axioms extendTight
#print axioms segmentTight
#print axioms lemma9

