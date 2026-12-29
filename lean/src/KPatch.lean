import KGamma
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}

def levelPatch (u : Plane → Plane) (K S : Set Plane) (c lam : ℝ) :=
  gammaLevel u ((K ∩ S) ∩ {p | X (jacobian u p) = c}) c lam

set_option maxHeartbeats 1000000 in
theorem gammaSigma (hs : ContDiff ℝ ∞ u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (reg : ∀ q ∈ K, X (jacobian u q) ≤ c)
    (k : IsCompact S)
    (N1 : ∀ s, X (jacobian u s) = c → |Y (jacobian u s)| < c)
    (N2 : ∀ s, X (jacobian u s) = c → 0 < ‖fderiv ℝ (fun y => X (jacobian u y)) s‖)
    {lam : ℝ} (hl : 0 < lam) :
    IsCompact (levelPatch u K S c lam) ∧
    ∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ side γ : ℝ, γ ≤ m →
      IsCompact (sigmaGraph u K (levelPatch u K S c lam) c side γ) ∧
      ∀ z ∈ sigmaGraph u K (levelPatch u K S c lam) c side γ,
        r ≤ dist z.1 z.2 ∧ m ≤ |levelDir u z.1 z.2| := by
  let T := (K ∩ S) ∩ {p | X (jacobian u p) = c}
  have kt : IsCompact T := (k.inter_left hk).inter_right
    (isClosed_eq (Xc.comp (jacSmooth (hs.of_le (by simp)))) continuous_const)
  have gap (x) (h : x ∈ T) : |Y (jacobian u x)| < X (jacobian u x) :=
    (N1 x h.2).trans_eq (Eq.symm h.2)
  have v : IsCompact (levelPatch u K S c lam) := gammaCompact hs kt gap lam
  refine ⟨v,sigmaCompact hs ha hp hc hk reg v (fun _ h => h.1.2) (fun _ h => gap _ h.1) ?_⟩
  rintro s ⟨a,t,unit,sat,bd⟩ w hw ew
  have p := (mul_pos hl (N2 s a.2)).trans_le bd
  have l := abs_pos.mp p
  rcases topUnique (one_pos.trans hc) a.2 (N1 s a.2) unit hw sat ew with rfl|rfl
  · exact l
  · rw [map_neg];exact neg_ne_zero.mpr l

theorem tiltZero {p q : Plane} (hc : 0 < c) (reg : X (jacobian u p) ≤ c)
    (n : p ≠ q) (tight : slack u c p q = 0) (zero : tilt u c p q ≤ 0) :
    fderiv ℝ u p (rayDir p q) = c • rayDir (u p) (u q) := by
  have b := rayUnit (dist_pos.mp ((mul_pos hc (dist_pos.mpr n)).trans_eq (sub_eq_zero.mp tight)))
  apply topVector hc reg (rayUnit n) b
  apply le_antisymm
  · have d := real_inner_le_norm (rayDir (u p) (u q)) (fderiv ℝ u p (rayDir p q))
    have g := (fderiv ℝ u p).le_opNorm (rayDir p q)
    rw [rayUnit n,mul_one] at g
    rw [b,one_mul] at d
    exact d.trans (g.trans ((jacOp _).trans reg))
  · exact sub_nonpos.mp zero
#print axioms gammaSigma
#print axioms tiltZero
