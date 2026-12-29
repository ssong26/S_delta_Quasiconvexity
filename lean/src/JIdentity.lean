import JVelocity
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}

set_option maxHeartbeats 3200000 in
theorem farIdentities (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 1 < c) (eq : EqOn v u K)
    (per : AffPer A v) (hb : 0 < β) {e : Facing}
    {i : ℕ} {j : Bool} {S : Set ℝ} (sub : S ⊆ lineS u K c i)
    {p : ℝ → Plane} {n : Fin 2 → ℤ}
    (lifted : ∀ x ∈ S, p x + shift n = (endPair u K c (i,x,j)).1)
    (tile : ∀ x ∈ S, p x = (tilePair u K c (i,x,j)).1)
    (arc : ∀ x ∈ S, tilePair u K c (i,x,j) ∈ arcPairs u K c β e) :
    ∀ᵐ w ∂volume, w ∈ S → ∀ P, HasDerivAt p P w →
      let z : EndIndex := (i,w,j)
      let d := |crossCoord e P|
      ∃ F : Mat, ∃ U y J J' : ℝ,
        Gc c F = Gc c (jacobian u (p w)) ∧
        tangentCost c F = sliceD u c e (p w) (tilePair u K c z).2 * U * (y+c) ∧
        U*d = J ∧ y*J = J' ∧ edgeM u v K c z = c*J+J' ∧ 0 ≤ edgeM u v K c z := by
  have cp : 0 < c := one_pos.trans hc
  have mp : MapsTo p S K := fun x m => tile x m ▸ (arc x m).1.2.1
  filter_upwards [chartVelocity hs hp hk hv cp eq sub lifted, endpointTangent hs cp hk mp,
    stripOrientation hs.continuous hp hk hv cp eq i,edgePositive hs.continuous hp hk hv cp eq per i]
    with w vel tan orient pos m P dp
  intro z d
  let q := (tilePair u K c z).2
  have a : (p w,q) ∈ arcPairs u K c β e := by rw [tile w m];exact arc w m
  have k := tan m P dp q a.1.2.2.1 a.1.2.2.2.2.1 a.1.2.2.2.2.2
  obtain ⟨gc,_,cost,speed,ratio⟩ := farPoint hs hc hb a k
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
  refine ⟨_,_,_,_,_,gc,cost,?_,hv',rfl,pos (sub m) j⟩
  simpa only [areaSign,PiLp.zero_apply,sub_zero,d,crossCoord] using speed.trans jv
#print axioms farIdentities
