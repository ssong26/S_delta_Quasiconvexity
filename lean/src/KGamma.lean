import KShrink
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {S : Set Plane} {c : ℝ}

theorem unitParallel {t w : Plane} (ht : ‖t‖ = 1) (hw : ‖w‖ = 1)
    (a : areaSign 0 t w = 0) : w = t ∨ w = -t := by
  have k := frameDot ht w w
  rw [a,real_inner_self_eq_norm_sq,hw] at k
  have l : (⟪t,w⟫-1)*(⟪t,w⟫+1) = 0 := by linarith
  rcases mul_eq_zero.mp l with b|b
  · left
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have g := norm_sub_sq_real t w
    rw [ht,hw] at g
    rw [norm_sub_rev];nlinarith
  · right
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have g := norm_add_sq_real t w
    rw [ht,hw] at g
    rw [sub_neg_eq_add,add_comm];nlinarith

theorem topUnique {s t w : Plane} (hc : 0 < c) (lev : X (jacobian u s) = c)
    (gap : |Y (jacobian u s)| < c)
    (ht : ‖t‖ = 1) (hw : ‖w‖ = 1)
    (a : ‖fderiv ℝ u s t‖ = c) (b : ‖fderiv ℝ u s w‖ = c) :
    w = t ∨ w = -t := by
  let B := fderiv ℝ u s
  have h := saturatedAdjoint hc ((jacOp (u := u) s).trans lev.le) ht a w
  have gram (p q : Plane) : ‖p‖^2*‖q‖^2 = ⟪p,q⟫^2 + areaSign 0 p q^2 := by
    simp only [nsq,dot,areaSign,PiLp.zero_apply,sub_zero];ring
  have g := gram (B t) (B w)
  unfold B at g
  rw [a,b,h,jacArea,← xyDet,lev] at g
  have j := gram t w
  rw [ht,hw] at j
  have l : c^2*(c^2-Y (jacobian u s)^2)*areaSign 0 t w^2 = 0 := by
    linear_combination g - c^4*j
  apply unitParallel ht hw
  have p : 0 < c^2-Y (jacobian u s)^2 := sub_pos.mpr (by
    rw [← sq_abs (Y (jacobian u s))];exact pow_lt_pow_left₀ gap (abs_nonneg _) (by norm_num))
  by_contra d
  exact (mul_pos (mul_pos (sq_pos_of_pos hc) p) (sq_pos_of_ne_zero d)).ne' l

def gammaLevel (u : Plane → Plane) (S : Set Plane) (c lam : ℝ) :=
  {s ∈ S | ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u s t‖ = c ∧
    lam*‖fderiv ℝ (fun x => X (jacobian u x)) s‖ ≤
      |fderiv ℝ (fun x => X (jacobian u x)) s t|}

theorem gammaCompact (hs : ContDiff ℝ ∞ u) (k : IsCompact S)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s)) (lam : ℝ) :
    IsCompact (gammaLevel u S c lam) := by
  let T := S ×ˢ sphere (0:Plane) 1
  let f := fun x => X (jacobian u x)
  have d : ContinuousOn (fun z : Plane × Plane => fderiv ℝ f z.1) T := by
    intro p m
    have h : ContinuousAt (fderiv ℝ f) p.1 := (levelSmooth hs (gap p.1 m.1)).continuousAt_fderiv one_ne_zero
    exact (h.comp continuousAt_fst).continuousWithinAt
  have kt : IsCompact T := k.prod (isCompact_sphere _ _)
  let W := {z ∈ T | lam*‖fderiv ℝ f z.1‖ ≤ |fderiv ℝ f z.1 z.2|}
  have kw : IsCompact W := kt.of_isClosed_subset
    (kt.isClosed.isClosed_le (continuousOn_const.mul d.norm) (d.clm_apply continuous_snd.continuousOn).abs)
    (fun _ m => m.1)
  have h := hs.continuous_fderiv (by simp)
  have r := (kw.inter_right (isClosed_eq
    (show Continuous (fun z : Plane × Plane => ‖fderiv ℝ u z.1 z.2‖) by fun_prop)
      (continuous_const (y := c)))).image continuous_fst
  convert r using 1
  ext s
  constructor
  · rintro ⟨m,t,n,a,b⟩
    exact ⟨(s,t),⟨⟨⟨m,mem_sphere_zero_iff_norm.mpr n⟩,b⟩,a⟩,rfl⟩
  · rintro ⟨⟨x,t⟩,⟨⟨⟨m,n⟩,b⟩,a⟩,rfl⟩
    exact ⟨m,t,mem_sphere_zero_iff_norm.mp n,a,b⟩
#print axioms unitParallel
#print axioms topUnique
#print axioms gammaCompact
