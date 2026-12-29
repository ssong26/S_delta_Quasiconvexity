import FPeak
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
abbrev Facing := (sphere (0 : Plane) 1) × ℝ
variable {u : Plane → Plane} {K : Set Plane} {A : Mat} {c β : ℝ}

theorem jacSmooth (h : ContDiff ℝ 1 u) : Continuous (jacobian u) := by
  have e : jacobian u = jet 0 ∘ fderiv ℝ u := by
    funext x
    simp only [Function.comp_apply,jet,zero_add,jacobian]
  rw [e]
  exact (jetC 0).comp (h.continuous_fderiv one_ne_zero)

def farPairs (u : Plane → Plane) (K : Set Plane) (c β : ℝ) : Set (Plane × Plane) :=
  {z | z.1 ∈ cell ∧ z.1 ∈ K ∧ z.2 ∈ K ∧ X (jacobian u z.1) ≤ c-β ∧
    z.1 ≠ z.2 ∧ slack u c z.1 z.2 = 0}

theorem pairsCompact (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) : IsCompact (farPairs u K c β) := by
  obtain ⟨r,hr,loc⟩ := uniformChord hs hb
  obtain ⟨D,hD,b⟩ := farMargin hs.continuous ha hp hc
  obtain ⟨M,sub⟩ := (isBounded_iff_subset_closedBall (0 : Plane)).mp compactCell.isBounded
  let T := (cell ∩ K) ×ˢ (closedBall (0 : Plane) (D+M) ∩ K)
  have k : IsCompact T := (compactCell.inter_right hk).prod ((isCompact_closedBall _ _).inter_right hk)
  have h := hs.continuous
  have e : farPairs u K c β = T ∩ {z | X (jacobian u z.1) ≤ c-β} ∩
      {z | r ≤ dist z.1 z.2} ∩ {z | slack u c z.1 z.2 = 0} := by
    ext ⟨p,q⟩
    constructor
    · rintro ⟨m,a,d,x,n,s⟩
      have l := dist_pos.mpr n
      have t := sub_eq_zero.mp s
      have y : dist p q ≤ D := by
        by_contra! g
        nlinarith [b p q g.le]
      have j : r ≤ dist p q := by
        by_contra! g
        have i := loc p m c x q (by rw [dist_comm];exact g.le)
        rw [dist_comm (u q),dist_comm q] at i
        nlinarith
      have f : q ∈ closedBall (0 : Plane) (D+M) := by
        rw [mem_closedBall]
        linarith [dist_triangle q p 0,mem_closedBall.mp (sub m),dist_comm p q]
      exact ⟨⟨⟨⟨⟨m,a⟩,f,d⟩,x⟩,j⟩,s⟩
    · rintro ⟨⟨⟨⟨⟨m,a⟩,_,d⟩,x⟩,j⟩,s⟩
      exact ⟨m,a,d,x,dist_pos.mp (hr.trans_le j),s⟩
  rw [e]
  exact ((k.inter_right (isClosed_le (Xc.comp ((jacSmooth hs).comp continuous_fst)) continuous_const)).inter_right
    (isClosed_le continuous_const (by fun_prop))).inter_right (isClosed_eq (by unfold slack;fun_prop) continuous_const)

def arcPairs (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (e : Facing) :=
  farPairs u K c β ∩ (fun z => rayDir z.1 z.2) ⁻¹' closedBall (e.1 : Plane) (min e.2 (β/(4*c)))

def sliceD (u : Plane → Plane) (c : ℝ) (e : Facing) (p q : Plane) :=
  c*⟪rayDir p q,(e.1 : Plane)⟫ - ⟪rayDir (u p) (u q),fderiv ℝ u p (e.1 : Plane)⟫

theorem sliceFormula (hs : ContDiff ℝ 1 u) (c : ℝ) (e : Facing) {p q : Plane} (n : p ≠ q) :
    sliceD u c e p q = fderiv ℝ (supportH u c p q) p (e.1 : Plane) := by
  have d : DifferentiableAt ℝ (fun x => dist x q) p :=
    differentiableAt_id.dist ℝ (differentiableAt_const q) n
  have a := d.hasFDerivAt
  rw [distDerivative n] at a
  have f : fderiv ℝ (supportH u c p q) p = c • innerSL ℝ (rayDir p q) -
        (innerSL ℝ (rayDir (u p) (u q))).comp (fderiv ℝ u p) :=
    ((a.const_mul c).sub ((innerSL ℝ (rayDir (u p) (u q))).hasFDerivAt.comp p
      (((hs.differentiable one_ne_zero) p).hasFDerivAt.sub_const (u q)))).fderiv
  rw [f];rfl

theorem sliceLower (hc : 1 < c) (hb : 0 < β) {e : Facing} {p q : Plane}
    (m : (p,q) ∈ arcPairs u K c β e) : β/2 ≤ sliceD u c e p q := by
  obtain ⟨⟨_,_,_,x,n,s⟩,a⟩ := m
  have h : ‖(e.1 : Plane)‖ = 1 := mem_sphere_zero_iff_norm.mp e.1.property
  have l : u p ≠ u q := dist_pos.mp ((mul_pos (by linarith : 0 < c) (dist_pos.mpr n)).trans_eq
    (sub_eq_zero.mp s))
  have y := real_inner_le_norm (rayDir (u p) (u q)) (fderiv ℝ u p (e.1 : Plane))
  rw [rayUnit l,one_mul] at y
  have z := (fderiv ℝ u p).le_opNorm (e.1 : Plane)
  rw [h,mul_one] at z
  have t := real_inner_le_norm (rayDir p q) (rayDir p q - (e.1 : Plane))
  rw [inner_sub_right,real_inner_self_eq_norm_sq,rayUnit n,one_mul,← dist_eq_norm] at t
  have g := (le_div_iff₀ (by linarith : 0 < 4*c)).mp ((mem_closedBall.mp a).trans (min_le_right _ _))
  change X (jacobian u p) ≤ c-β at x
  unfold sliceD
  nlinarith [jacOp (u := u) p, mul_le_mul_of_nonneg_left t (by linarith : 0 ≤ c)]
#print axioms jacSmooth
#print axioms pairsCompact
#print axioms sliceFormula
#print axioms sliceLower

