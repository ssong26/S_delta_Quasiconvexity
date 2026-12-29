import MPick
import MLocal
import MCells
import NormalEight
import LActual
import EMargin
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}

theorem exTop (hs : ContDiff ℝ ∞ u) {s : Plane} (g : |Y (jacobian u s)| < X (jacobian u s)) :
    ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u s t‖ = X (jacobian u s) := by
  obtain ⟨τ,v⟩ := smoothTau hs g
  exact ⟨τ s,v.self_of_nhds.2.1,v.self_of_nhds.2.2⟩

/-- the curve where the top ray has slope at least `lam` -/
def slopeSet (u : Plane → Plane) (c lam : ℝ) :=
  gammaLevel u (closedBall 0 3 ∩ {p | X (jacobian u p) = c}) c lam

theorem slopeCurve (hs : ContDiff ℝ ∞ u) (hc : 1 < c) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c) (n1 : ∀ x, X (jacobian u x) = c → |Y (jacobian u x)| < c)
    (n2 : ∀ x, X (jacobian u x) = c → 0 < ‖fderiv ℝ F[u] x‖) {lam : ℝ} (hl : 0 < lam) :
    Curve u K (slopeSet u c lam) c := by
  have J := jacSmooth (hs.of_le (by simp) : ContDiff ℝ 1 u)
  refine ⟨hs,hc,hk,reg,?_,fun s m => m.1.2,fun s m => n1 s m.1.2,?_,?_,n1,n2⟩
  · refine gammaCompact hs ((isCompact_closedBall _ _).inter_right (isClosed_eq (Xc.comp J) continuous_const))
      (fun s m => ?_) lam
    exact (n1 s m.2).trans_eq (Eq.symm m.2)
  · rintro s ⟨a,t,ut,st,b⟩ w uw sw
    have p := (mul_pos hl (n2 s a.2)).trans_le b
    have l := abs_pos.mp p
    rcases topUnique (one_pos.trans hc) a.2 (n1 s a.2) ut uw st sw with rfl|rfl
    · exact l
    · rw [map_neg];exact neg_ne_zero.mpr l
  · rintro s ⟨a,t,ut,st,b⟩;exact ⟨t,ut,st⟩

theorem slopeMem (hs : ContDiff ℝ ∞ u) (n1 : ∀ x, X (jacobian u x) = c → |Y (jacobian u x)| < c)
    (n2 : ∀ x, X (jacobian u x) = c → 0 < ‖fderiv ℝ F[u] x‖) {lam : ℝ} {s : Plane} (b : ‖s‖ ≤ 3)
    (lev : X (jacobian u s) = c) (a : lam < alpha8 u s) : s ∈ slopeSet u c lam := by
  have ex := exTop hs ((n1 s lev).trans_eq lev.symm)
  have e : topRay8 u s = ex.choose := by unfold topRay8;rw [dif_pos ex]
  have z := ex.choose_spec
  rw [← e] at z
  refine ⟨⟨mem_closedBall_zero_iff.mpr b,lev⟩,topRay8 u s,z.1,z.2.trans lev,?_⟩
  unfold alpha8 at a
  have g : ‖grad F[u] s‖ = ‖fderiv ℝ F[u] s‖ := by simp [grad]
  dsimp only at a
  rw [g,abs_div,abs_norm,lt_div_iff₀ (n2 s lev)] at a
  exact a.le

theorem bandFinite (hs : ContDiff ℝ ∞ u) (hp : AffPer A u)
    (n1 : ∀ x, X (jacobian u x) = c → |Y (jacobian u x)| < c)
    (n2 : ∀ x, X (jacobian u x) = c → 0 < ‖fderiv ℝ F[u] x‖)
    (N3 : ∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ unitTile | X (jacobian u p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian u p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian u x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian u x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ)) :
    IsFiniteMeasure (curveMeasure8 u c) := by
  obtain ⟨C,hC,κ,_,r,hr,n⟩ := N3
  have := (bandLength8 hs hp hC (fun s m => (n1 s m.2).trans_eq (Eq.symm m.2)) (fun s m => n2 s m.2)
    (n c (by rw [sub_self,abs_zero];exact hr))).1
  exact ⟨by rw [curveMeasure8,Measure.restrict_apply_univ];exact this.trans_lt ENNReal.ofReal_lt_top⟩

theorem cutPer (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K) (ξ ε : ℝ) :
    PerSet (cutA u K c ξ ε) := (trimAllowed hu hp hk.1 hk.2.1 _).2.1

theorem cutPartner {ξ ε : ℝ} (hx : ξ < 1/2) (he : 0 < ε) {p : Plane} (m : p ∈ K \ cutB u K c ξ ε) :
    ∃ q ∈ K, p ≠ q ∧ slack u c p q < ε*dist p q ∧ (p ∉ cutA u K c ξ ε → slack u c p q ≤ (1/2+ξ)*ε*dist p q) := by
  have key (q : Plane) (b : ℝ) (h : ¬dist (u p) (u q) ≤ (c-b)*dist p q) : p ≠ q ∧ slack u c p q < b*dist p q := by
    constructor
    · rintro rfl;simp at h
    · unfold slack;linarith
  by_cases a : p ∈ cutA u K c ξ ε
  · have : ∃ q ∈ cutA u K c ξ ε, ¬dist (u p) (u q) ≤ (c-ε)*dist p q := by
      by_contra! w;exact m.2 ⟨a,w⟩
    obtain ⟨q,mq,n⟩ := this
    exact ⟨q,mq.1,(key q ε n).1,(key q ε n).2,fun z => (z a).elim⟩
  · have : ∃ q ∈ K, ¬dist (u p) (u q) ≤ (c-(1/2+ξ)*ε)*dist p q := by
      by_contra! w;exact a ⟨m.1,w⟩
    obtain ⟨q,mq,n⟩ := this
    obtain ⟨ne,sl⟩ := key q _ n
    refine ⟨q,mq,ne,sl.trans_le ?_,fun _ => sl.le⟩
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    nlinarith

/-- partners are at bounded distance -/
theorem partnerBound (hu : Continuous u) (hA : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c) :
    ∃ D > (0:ℝ), ∀ ε ≤ (c-1)/2, ∀ p q, slack u c p q < ε*dist p q → dist p q ≤ D := by
  obtain ⟨D,hD,h⟩ := farMargin hu hA hp hc
  refine ⟨D,hD,fun ε he p q s => ?_⟩
  by_contra! w
  have := h p q w.le
  have := mul_le_mul_of_nonneg_right he (dist_nonneg (x := p) (y := q))
  unfold slack at s
  linarith
#print axioms slopeCurve
#print axioms bandFinite
#print axioms slopeMem
