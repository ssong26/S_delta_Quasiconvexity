import D8Strip
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem closestSpec8 {f : Plane → ℝ} (hf : Continuous f) {c : ℝ} {z : Plane}
    (hz : f z = c) (p : Plane) :
    f (closest8 f c p) = c ∧ ∀ y, f y = c → dist p (closest8 f c p) ≤ dist p y := by
  have hn : {z | f z = c}.Nonempty := ⟨z,hz⟩
  unfold closest8
  rw [dite_eq_left hn]
  have spec := (isClosed_closure.exists_infDist_eq_dist (closure_nonempty_iff.mpr hn) p).choose_spec
  have eq : closure {z | f z = c} = {z | f z = c} := (isClosed_eq hf continuous_const).closure_eq
  refine ⟨(Set.ext_iff.mp eq _).mp spec.1,?_⟩
  intro y hy
  rw [← spec.2,eq]
  exact infDist_le_dist_of_mem hy

theorem thickProjection8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {c d D G L Λ : ℝ} (hd : 0 ≤ d) (small : 2*D*G ≤ 1) (pos : 0 < G)
    (hG : G ≤ 1) (hL : 0 ≤ L) (hD : 0 < D)
    {α : Plane → ℝ} (lip : ∀ p ∈ band8 u c, ∀ q ∈ band8 u c, α p ≤ α q + L*dist p q)
    {S : Set Plane} (sub : S ⊆ cell) :
    let f := fun x => X (jacobian u x)
    let π := closest8 f c
    (∀ p ∈ S, f (π p) = c ∧ dist p (π p) + d ≤ D*G ∧ α (π p) ≤ Λ*Real.sqrt G) →
    ∀ x ∈ ⋃ p ∈ S, closedBall p d,
      π x ∈ low8 α ((Λ+2*D*L)*Real.sqrt G) ∩ band8 u c ∧
      dist x (π x) ≤ D*G ∧ (∀ y, f y = f (π x) → dist x (π x) ≤ dist x y) := by
  intro f π h x i
  obtain ⟨p,j,b⟩ := mem_iUnion₂.mp i
  obtain ⟨lev,cl,al⟩ := h p j
  have hf : Continuous f := Xc.comp (jacSmooth (hs.of_le (by simp)))
  obtain ⟨e,minim⟩ := closestSpec8 hf lev x
  have n : ‖p‖ ≤ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),nsq]
    obtain ⟨a₁,b₁⟩ := sub j 0
    obtain ⟨a₂,b₂⟩ := sub j 1
    nlinarith
  have t : dist x (π p) ≤ D*G := by linarith [dist_triangle x p (π p),mem_closedBall.mp b]
  have a : dist x (π x) ≤ D*G := (minim _ lev).trans t
  have w : dist (π x) (π p) ≤ 2*D*G := by linarith [dist_triangle_left (π x) (π p) x]
  have l : π p ∈ band8 u c := by
    refine ⟨mem_closedBall.mpr ?_,lev⟩
    have r := dist_triangle (π p) p 0
    rw [dist_comm (π p) p,dist_zero_right p] at r
    linarith
  have k : π x ∈ band8 u c := by
    refine ⟨mem_closedBall.mpr ?_,e⟩
    have r := dist_triangle (π x) p 0
    rw [dist_zero_right p] at r
    linarith [dist_triangle_left (π x) p x,mem_closedBall.mp b,dist_nonneg (x := p) (y := π p)]
  refine ⟨⟨?_,k⟩,a,fun y z => minim _ (z.trans e)⟩
  change α (π x) ≤ _
  have sq : G ≤ Real.sqrt G := by nlinarith [Real.sq_sqrt pos.le,Real.sqrt_nonneg G]
  linarith [lip _ k _ l,mul_le_mul_of_nonneg_left
    (w.trans (mul_le_mul_of_nonneg_left sq (by positivity))) hL]
#print axioms closestSpec8
#print axioms thickProjection8
