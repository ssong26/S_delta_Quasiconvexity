import A8Projection
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey

theorem compactTube8 {f : Plane → ℝ} {T : Set Plane} (k : IsCompact T)
    (smooth : ∀ s ∈ T, ContDiffAt ℝ 2 f s) {m : ℝ} (hm : 0 < m)
    (reg : ∀ s ∈ T, m ≤ ‖fderiv ℝ f s‖) :
    ∃ δ > (0:ℝ), ∀ D ∈ Ioo (0:ℝ) δ, ∀ (S E : Set Plane) (π : Plane → Plane),
      MapsTo π S (E ∩ T) → (∀ p ∈ S, dist p (π p) ≤ D) →
      (∀ p ∈ S, ∀ z, f z = f (π p) → dist p (π p) ≤ dist p z) →
      volume S ≤ μH[1] E * ENNReal.ofReal (16*D) := by
  obtain ⟨d,hd,L,hL,h⟩ := uniformDerivativeLip k smooth
  refine ⟨min d (m/L),lt_min hd (by positivity),?_⟩
  intro D hD S E π sub close cl
  have a := lt_min_iff.mp hD.2
  have b : L*D ≤ m := by rw [mul_comm];exact ((lt_div_iff₀ hL).mp a.2).le
  apply normalTube8 (f := f) (π := π) hD.1 hm b (fun _ i => (sub i).1) close
  · intro p i
    simpa [grad] using reg _ (sub i).2
  · intro p i
    exact closestNormal8 (smooth _ (sub i).2) (hm.trans_le (reg _ (sub i).2)) (cl p i)
  · intro x hx y hy w
    simpa [grad] using (h _ (sub hy).2 (π x) (w.trans_lt a.1)).2
#print axioms compactTube8
