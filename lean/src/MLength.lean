import KTilt
import KQuad
import KLip
import B1Chord
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}

theorem nearLinear {f : Plane → ℝ} (k : IsCompact S)
    (smooth : ∀ s ∈ S, ContDiffAt ℝ 2 f s) {η : ℝ} (he : 0 < η) :
    ∃ δ > (0:ℝ), ∀ s ∈ S, ∀ x y : Plane, dist x s < δ → dist y s < δ →
      |f x - f y - fderiv ℝ f s (x-y)| ≤ η*dist x y := by
  obtain ⟨r,hr,C,hC,h⟩ := uniformDerivativeLip k smooth
  refine ⟨min r (η/C),by positivity,?_⟩
  intro s m x y hx hy
  have a := (convex_ball s (min r (η/C))).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fun z => fderiv ℝ f z) (φ := fderiv ℝ f s) (C := η)
    (fun z mz => ((h s m z (lt_of_lt_of_le (mem_ball.mp mz) (min_le_left _ _))).1.hasFDerivAt.hasFDerivWithinAt))
    (fun z mz => by
      have b := h s m z (lt_of_lt_of_le (mem_ball.mp mz) (min_le_left _ _))
      rw [← dist_eq_norm]
      refine b.2.trans ?_
      have d := lt_of_lt_of_le (mem_ball.mp mz) (min_le_right _ _)
      rw [lt_div_iff₀ hC] at d
      linarith)
    (mem_ball.mpr hy) (mem_ball.mpr hx)
  rwa [Real.norm_eq_abs,← dist_eq_norm] at a

theorem topSlope (hs : ContDiff ℝ ∞ u) (hc : 1 < c)
    (k : IsCompact S) (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s))
    (trans : ∀ s ∈ S, ∀ t : Plane, ‖t‖ = 1 → ‖fderiv ℝ u s t‖ = c →
      fderiv ℝ (fun y => X (jacobian u y)) s t ≠ 0) :
    ∃ m > (0:ℝ), ∀ s ∈ S, ∀ x : Plane, dist x s < m → ∀ t : Plane, ‖t‖ = 1 →
      c-m ≤ ‖fderiv ℝ u x t‖ → m ≤ |fderiv ℝ (fun y => X (jacobian u y)) s t| := by
  let T := S ×ˢ sphere (0:Plane) 1
  let F := fun p : Plane × Plane => c-‖fderiv ℝ u p.1 p.2‖
  let D := fun p : Plane × Plane => |fderiv ℝ (fun y => X (jacobian u y)) p.1 p.2|
  have kt : IsCompact T := k.prod (isCompact_sphere _ _)
  have cd := hs.continuous_fderiv (by simp)
  have cf : Continuous F := by unfold F;fun_prop
  have cD : ContinuousOn D T := by
    intro p m
    have df := (levelSmooth hs (gap p.1 m.1)).continuousAt_fderiv one_ne_zero
    exact ((df.comp continuousAt_fst).clm_apply continuousAt_snd).abs.continuousWithinAt
  obtain ⟨r,hr,h⟩ := compactThreshold kt (f := fun p => max (F p) (D p)) (cf.continuousOn.sup cD) (by
    rintro ⟨s,t⟩ ⟨ms,mt⟩
    have h1 : ‖t‖ = 1 := mem_sphere_zero_iff_norm.mp mt
    have l := (fderiv ℝ u s).le_opNorm t
    rw [h1,mul_one] at l
    have j := l.trans ((jacOp _).trans (lev _ ms).le)
    by_cases w : ‖fderiv ℝ u s t‖ = c
    · exact lt_max_of_lt_right (abs_pos.mpr (trans s ms t h1 w))
    · exact lt_max_of_lt_left (sub_pos.mpr (lt_of_le_of_ne j w)))
  obtain ⟨δ,hd,C,hC,l⟩ := uniformDerivativeLipE k (f := u) (fun s _ => (hs.of_le (by simp)).contDiffAt)
  refine ⟨min (r/2) (min δ (r/(4*C))),by positivity,?_⟩
  intro s ms x dx t ht low
  have a1 := min_le_left (r/2) (min δ (r/(4*C)))
  have a2 := (min_le_right (r/2) (min δ (r/(4*C)))).trans (min_le_left _ _)
  have a3 := (min_le_right (r/2) (min δ (r/(4*C)))).trans (min_le_right _ _)
  have e := (l s ms x (dx.trans_le a2)).2
  have f := (fderiv ℝ u x - fderiv ℝ u s).le_opNorm t
  rw [ht,mul_one,← dist_eq_norm,sub_apply] at f
  have g := norm_sub_norm_le (fderiv ℝ u x t) (fderiv ℝ u s t)
  have i : C*dist x s ≤ r/4 := by
    have := (dx.trans_le a3).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  rcases le_max_iff.mp (h (s,t) ⟨ms,mem_sphere_zero_iff_norm.mpr ht⟩) with w|w
  · change r ≤ c-‖fderiv ℝ u s t‖ at w
    exfalso;linarith
  · exact (a1.trans (by linarith)).trans w

theorem tiltNorm {p q : Plane} (ne : u p ≠ u q) :
    c-tilt u c p q ≤ ‖fderiv ℝ u p (rayDir p q)‖ := by
  have a := real_inner_le_norm (rayDir (u p) (u q)) (fderiv ℝ u p (rayDir p q))
  rw [show ‖rayDir (u p) (u q)‖ = 1 from rayUnit ne,one_mul] at a
  unfold tilt;linarith

theorem lengthLow (hs : ContDiff ℝ ∞ u) (hc : 1 < c)
    (k : IsCompact S) (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s))
    (trans : ∀ s ∈ S, ∀ t : Plane, ‖t‖ = 1 → ‖fderiv ℝ u s t‖ = c →
      fderiv ℝ (fun y => X (jacobian u y)) s t ≠ 0) :
    ∃ a > (0:ℝ), ∀ s ∈ S, ∀ p q : Plane, dist p s < a → ∀ ε > (0:ℝ), ε < c →
      p ≠ q → 4*ε < c-X (jacobian u p) → X (jacobian u q) ≤ c → tilt u c p q ≤ a →
      slack u c p q < ε*dist p q → a ≤ dist p q := by
  obtain ⟨m,hm,top⟩ := topSlope hs hc k lev gap trans
  obtain ⟨δ,hd,lin⟩ := nearLinear (f := fun y => X (jacobian u y)) k
    (fun s w => levelSmoothTwo hs (gap s w)) (show 0 < m/8 by positivity)
  refine ⟨min m (δ/2),by positivity,?_⟩
  intro s ms p q dp ε he hεc ne gp rq ti sl
  by_contra! short
  let L := dist p q
  let t := rayDir p q
  have hL : 0 < L := dist_pos.mpr ne
  have nu : u p ≠ u q := by
    intro h
    unfold slack at sl
    rw [h,dist_self,sub_zero] at sl
    nlinarith [lt_of_mul_lt_mul_right sl hL.le]
  have ht : ‖t‖ = 1 := rayUnit ne
  have dp1 := dp.trans_le (min_le_left _ _)
  have dp2 := dp.trans_le (min_le_right _ _)
  have sh := short.trans_le (min_le_right _ _)
  have low := top s ms p dp1 t ht (by
    have := tiltNorm (c := c) nu
    have := ti.trans (min_le_left _ _)
    linarith)
  obtain ⟨r,⟨r0,rL⟩,eq⟩ := chord8 hs ne nu
  change r < L at rL
  have pt (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ L) :
      |X (jacobian u (p-x • t)) - X (jacobian u p) + x*fderiv ℝ (fun y => X (jacobian u y)) s t| ≤ m/8*x := by
    have nn : dist (p-x • t) p = x := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,ht,mul_one,Real.norm_eq_abs,abs_of_nonneg h0]
    have a := lin s ms (p-x • t) p (by
      have := dist_triangle (p-x • t) p s
      change L < _ at sh
      linarith) (by linarith)
    rw [nn,show p-x • t-p = -(x • t) by abel,map_neg,map_smul,smul_eq_mul,sub_neg_eq_add] at a
    exact a
  have en : p-L • t = q := by unfold L t;rw [rayScale];abel
  have e1 := abs_le.mp (pt r r0.le rL.le)
  have e2 := abs_le.mp (pt (L-r) (by linarith) (by linarith))
  have e3 := abs_le.mp (pt L hL.le le_rfl)
  rw [en] at e3
  have nn (x : ℝ) : ⟪rayDir (u p) (u q),fderiv ℝ u (p-x • t) t⟫ ≤ X (jacobian u (p-x • t)) := by
    have a := real_inner_le_norm (rayDir (u p) (u q)) (fderiv ℝ u (p-x • t) t)
    have j := (fderiv ℝ u (p-x • t)).le_opNorm t
    rw [show ‖rayDir (u p) (u q)‖ = 1 from rayUnit nu,one_mul] at a
    rw [ht,mul_one] at j
    exact a.trans (j.trans (jacOp _))
  have sum := mul_le_mul_of_nonneg_right (add_le_add (nn r) (nn (L-r))) hL.le
  have eq' : (⟪rayDir (u p) (u q),fderiv ℝ u (p-r • t) t⟫+⟪rayDir (u p) (u q),fderiv ℝ u (p-(L-r) • t) t⟫)*L =
    2*dist (u p) (u q) := eq
  rw [eq'] at sum
  have sl' : c*L-dist (u p) (u q) < ε*L := sl
  have key : 2*(c-ε) < X (jacobian u (p-r • t)) + X (jacobian u (p-(L-r) • t)) := by
    refine lt_of_mul_lt_mul_right ?_ hL.le
    linarith
  set κ := fderiv ℝ (fun y => X (jacobian u y)) s t
  rcases le_abs.mp low with h|h
  · have := mul_le_mul_of_nonneg_left h hL.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left h hL.le
    nlinarith
#print axioms nearLinear
#print axioms topSlope
#print axioms lengthLow
