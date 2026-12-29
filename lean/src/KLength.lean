import KLock
open Set MeasureTheory
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c : ℝ}

theorem nearLongest (hs : ContDiff ℝ 1 u) (hc : 0 < c) (hk : allowed u c K)
    {S : Set ℝ} {p : ℝ → Plane} (mp : MapsTo p S K) :
    ∀ᵐ w ∂volume, w ∈ S → ∀ T : Plane, HasDerivAt p T w → ‖T‖ = 1 →
      X (jacobian u (p w)) = c →
      ∀ r : Plane, outerPair u K c (p w) r →
      fderiv ℝ u (p w) (rayDir (p w) r) = c • rayDir (u (p w)) (u r) →
      ∀ q ∈ K, p w ≠ q → slack u c (p w) q = 0 →
        c*dist (rayDir (p w) q) (rayDir (p w) r) <
          (c-|Y (jacobian u (p w))|)*|areaSign 0 (rayDir (p w) r) T| →
        rayDir (p w) q = rayDir (p w) r ∧
        rayDir (u (p w)) (u q) = rayDir (u (p w)) (u r) ∧ dist (p w) q ≤ dist (p w) r := by
  filter_upwards [endpointTangent hs hc hk mp] with w h m T d ht lev r o sat q mq n s small
  have nr := o.2.2.1
  have sr := o.2.2.2.1
  have a := dist_pos.mp ((mul_pos hc (dist_pos.mpr n)).trans_eq (sub_eq_zero.mp s))
  have b := dist_pos.mp ((mul_pos hc (dist_pos.mpr nr)).trans_eq (sub_eq_zero.mp sr))
  have contract := rayContraction hc hk mq o.2.1 n nr s sr
  have tan := h m T d q mq n s
  rw [slackLinear hs n a] at tan
  obtain ⟨x,y⟩ := nearLock hc lev sat (rayUnit nr) (rayUnit b) (rayUnit n)
    (rayUnit a) ht contract (sub_eq_zero.mp tan) small
  exact ⟨x,y,o.2.2.2.2 q mq s x⟩
#print axioms nearLongest
