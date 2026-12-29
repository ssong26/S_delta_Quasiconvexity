import KRegion
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}

theorem nearRatio {p t b : Plane} (hc : 0 < c) (lev : X (jacobian u p) = c)
    (sat : fderiv ℝ u p t = c • b) (P : Plane) :
    Y (jacobian u p) * areaSign 0 t P = areaSign 0 b (fderiv ℝ u p P) := by
  have h := jacArea u p t P
  rw [sat,← xyDet,lev] at h
  have e (z : Plane) : areaSign 0 (c • b) z = c * areaSign 0 b z := by simp [areaSign];ring
  rw [e,mul_assoc] at h
  exact (mul_left_cancel₀ hc.ne' h).symm

set_option maxHeartbeats 2800000 in
theorem nearIdentities (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 1 < c) (eq : EqOn v u K)
    (per : AffPer A v)
    {i : ℕ} {j : Bool} {S : Set ℝ} (sub : S ⊆ lineS u K c i)
    {p : ℝ → Plane} {n : Fin 2 → ℤ}
    (lifted : ∀ x ∈ S, p x + shift n = (endPair u K c (i,x,j)).1)
    (tile : ∀ x ∈ S, p x = (tilePair u K c (i,x,j)).1) :
    ∀ᵐ w ∂volume, w ∈ S → ∀ P, HasDerivAt p P w →
      let z : EndIndex := (i,w,j)
      let q := (tilePair u K c z).2
      X (jacobian u (p w)) = c →
      fderiv ℝ u (p w) (rayDir (p w) q) = c • rayDir (u (p w)) (u q) →
      (Y (jacobian u (p w))+c) * |areaSign 0 (rayDir (p w) q) P| = edgeM u v K c z ∧
        0 ≤ edgeM u v K c z := by
  have cp : 0 < c := one_pos.trans hc
  filter_upwards [chartVelocity hs hp hk hv cp eq sub lifted,
    stripOrientation hs.continuous hp hk hv cp eq i,edgePositive hs.continuous hp hk hv cp eq per i]
    with w vel orient pos m P dp
  intro z q lev sat
  have ratio := nearRatio cp lev sat P
  have r : radial u K c z ∈ Icc (radial u K c (i,w,false)) (radial u K c (i,w,true)) := by
    have l := (chartBounds (sub m)).1.trans (chartBounds (sub m)).2
    unfold z
    cases j <;> exact ⟨by first | exact le_rfl | exact l.le,by first | exact le_rfl | exact l.le⟩
  have o := orient (sub m) _ r
  obtain ⟨f,g⟩ := vel m P dp
  let H := areaSign 0 (imageAxis u K c i w) (derivWithin (v ∘ lineAt (codeAt i)) (lineS u K c i) w +
    (c*radial u K c z) • derivWithin (imageAxis u K c i) (lineS u K c i) w)
  have ax := tileAxes (K := K) (c := c) hp z
  rw [← show p w = (tilePair u K c z).1 from tile w m] at ax
  change (rayDir (p w) q = axis u K c i w ∧ rayDir (u (p w)) (u q) = imageAxis u K c i w) ∨
    (rayDir (p w) q = -axis u K c i w ∧ rayDir (u (p w)) (u q) = -imageAxis u K c i w) at ax
  obtain ⟨jv,hv'⟩ := endSign (H := H) o (by
    rcases ax with h|h
    · left;rw [h.1,h.2];exact ⟨f,g⟩
    · right
      have neg (x y : Plane) : areaSign 0 (-x) y = -areaSign 0 x y := by simp [areaSign];ring
      rw [h.1,h.2,neg,neg,f,g];exact ⟨rfl,rfl⟩) ratio

  refine ⟨?_,pos (sub m) j⟩
  rw [jv,add_mul,hv',add_comm]
  rfl
#print axioms nearRatio
#print axioms nearIdentities
