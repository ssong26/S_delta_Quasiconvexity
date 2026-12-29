import A8Distance
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def band8 (u : Plane → Plane) (c : ℝ) :=
  closedBall (0 : Plane) 3 ∩ {x | X (jacobian u x) = c}

theorem bandArea8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {a B m g r : ℝ} (hm : 0 < m) (hg : 0 < g) (hr : 0 < r)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) :
    let f := fun x => X (jacobian u x)
    ∃ δ > (0:ℝ), ∀ c ∈ Icc a B, ∀ w ∈ Ioo (0:ℝ) δ,
      (∀ p ∈ cell, f p ≤ c → c-f p ≤ w → f (closest8 f c p) = c) ∧
      ∀ S ⊆ cell, (∀ p ∈ S, f p ≤ c ∧ c-f p ≤ w) →
        ∀ E : Set Plane, MapsTo (closest8 f c) S E →
        volume S ≤ μH[1] (E ∩ band8 u c) * ENNReal.ofReal (16*(2*w/m)) := by
  intro f
  have hf : Continuous f := Xc.comp (jacSmooth (hs.of_le (by simp)))
  let T := closedBall (0 : Plane) 3 ∩ f ⁻¹' Icc a B
  have k : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hf)
  have sm : ∀ c ∈ Icc a B, ∀ p, |f p-c| < r → ContDiffAt ℝ 2 f p := by
    intro c hc p j
    exact levelSmoothTwo hs (by linarith [N1 c hc p j])
  obtain ⟨d,hd,t⟩ := compactTube8 (f := f) k
    (fun s i => sm _ i.2 s (by simpa using hr)) hm
    (fun s i => N2 _ i.2 s (by change |f s-f s| < r;simpa using hr))
  refine ⟨min r (min d 1*m/2),by positivity,?_⟩
  intro c hc w hw
  have l := lt_min_iff.mp hw.2
  have b : 2*w/m < min d 1 := (div_lt_iff₀ hm).mpr (by linarith)
  have z := lt_min_iff.mp b
  have h := @distance8 f hf c m r hm (fun p j =>
    ⟨(sm c hc p j).differentiableAt (by norm_num),N2 c hc p j⟩)
  refine ⟨fun p _ i j => (@h p i (j.trans_lt l.1)).1,?_⟩
  intro S sub reg E maps
  have close : ∀ p ∈ S, dist p (closest8 f c p) ≤ 2*w/m := by
    intro p i
    exact (@h p (reg p i).1 ((reg p i).2.trans_lt l.1)).2.1.trans
      (div_le_div_of_nonneg_right (by linarith [(reg p i).2]) hm.le)
  apply t _ ⟨by have := hw.1;positivity,z.1⟩ S _ (closest8 f c) _ close
  · intro p i y e
    obtain ⟨j,_,v⟩ := h (reg p i).1 ((reg p i).2.trans_lt l.1)
    exact v y (e.trans j)
  · intro p i
    have j := (@h p (reg p i).1 ((reg p i).2.trans_lt l.1)).1
    have n : ‖p‖ ≤ 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),nsq]
      obtain ⟨a₁,b₁⟩ := sub i 0
      obtain ⟨a₂,b₂⟩ := sub i 1
      nlinarith
    have q : closest8 f c p ∈ closedBall (0 : Plane) 3 := by
      rw [mem_closedBall,dist_comm]
      have tri := dist_triangle (0 : Plane) p (closest8 f c p)
      rw [dist_zero_left,dist_zero_left] at tri
      rw [dist_zero_left]
      linarith [close p i]
    exact ⟨⟨maps i,q,j⟩,q,show f (closest8 f c p) ∈ Icc a B from j.symm ▸ hc⟩
#print axioms bandArea8
