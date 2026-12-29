import HOrient
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}

def chartMass (u v : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (w : ℝ) :=
  let S := lineS u K c i
  let l := lineAt (codeAt i)
  let t := axis u K c i
  let b := imageAxis u K c i
  radialMass c (t w) (b w) (deriv l w) (derivWithin t S w)
    (derivWithin (v ∘ l) S w) (derivWithin b S w)

theorem chartEndpoints (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    ∀ᵐ w ∂volume, w ∈ lineS u K c i →
      (∫ r in Ioo (radial u K c (i,w,false)) (radial u K c (i,w,true)),
        chartMass u v K c i w r) =
      dist (endsAt u K c i w).1 (endsAt u K c i w).2 / 2 *
        (edgeM u v K c (i,w,false) + edgeM u v K c (i,w,true)) := by
  filter_upwards [stripOrientation hu hp hk hv hc eq i] with w h m
  let p := (endsAt u K c i w).1
  let q := (endsAt u K c i w).2
  let l := lineAt (codeAt i) w
  have a : dist p l + dist l q = dist p q := (endsClean m.1.1.1).1.1.2.2.2.2.2
  rw [dist_comm p l] at a
  change _ = dist p q / 2 * _
  rw [← a]
  exact radialGain c (axis u K c i w) (imageAxis u K c i w) (deriv (lineAt (codeAt i)) w)
    (derivWithin (axis u K c i) (lineS u K c i) w)
    (derivWithin (v ∘ lineAt (codeAt i)) (lineS u K c i) w)
    (derivWithin (imageAxis u K c i) (lineS u K c i) w)
    (show -dist l p ≤ dist l q from (neg_nonpos.mpr dist_nonneg).trans dist_nonneg) (h m)
#print axioms chartEndpoints
