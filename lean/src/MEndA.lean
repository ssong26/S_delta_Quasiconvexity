import MFirst
import TMaximal
import KIdentity
import FCover
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

theorem betweenRay {x s r : Plane} (h : dist x s+dist s r = dist x r) (n : x ≠ s) (m : s ≠ r) :
    rayDir s x = -rayDir s r := by
  have a := (dist_add_dist_eq_iff.mp h).sameRay_vsub
  have b := a.inv_norm_smul_eq (vsub_ne_zero.mpr n.symm) (vsub_ne_zero.mpr m.symm)
  simp only [vsub_eq_sub] at b
  unfold rayDir
  rw [dist_eq_norm,dist_eq_norm,b,norm_sub_rev s r,← smul_neg,neg_sub]

theorem segmentParts {x s r y : Plane} (hk : allowed u c K) (hc : 0 < c) (mx : x ∈ K) (ms : s ∈ K)
    (mr : r ∈ K) (my : y ∈ K) (t : slack u c x y = 0) (d : dist x y = dist x s+dist s r+dist r y) :
    slack u c x s = 0 ∧ slack u c s r = 0 ∧ slack u c r y = 0 ∧
      dist (u x) (u s)+dist (u s) (u r) = dist (u x) (u r) := by
  have l (p) (hp : p ∈ K) (q) (hq : q ∈ K) : dist (u p) (u q) ≤ c*dist p q := by
    have := hk.2.2.dist_le_mul p hp q hq
    rwa [Real.coe_toNNReal _ hc.le] at this
  have a := l x mx s ms
  have b := l s ms r mr
  have e := l r mr y my
  have f := dist_triangle4 (u x) (u s) (u r) (u y)
  have g := dist_triangle (u x) (u r) (u y)
  have h := dist_triangle (u x) (u s) (u r)
  unfold slack at t ⊢
  rw [d] at t
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem Inward.noBehind (h : Inward u K S c γ P P₀ L) (hγ : 0 ≤ γ) {s r x y : Plane} (m : s ∈ P)
    (mr : r ∈ K) (n : s ≠ r) (mx : x ∈ K) (my : y ∈ K) (tl : tilt u c s r ≤ 0) (t : slack u c x y = 0)
    (d : dist x y = dist x s+dist s r+dist r y) : x = s := by
  have C := h.crv
  by_contra ne
  have sK := h.P₀K (h.PP m)
  obtain ⟨a,b,_,e⟩ := segmentParts C.hk C.cp mx sK mr my t d
  have n1 : u x ≠ u s := dist_pos.mp ((mul_pos C.cp (dist_pos.mpr ne)).trans_eq (sub_eq_zero.mp a))
  have n2 : u s ≠ u r := dist_pos.mp ((mul_pos C.cp (dist_pos.mpr n)).trans_eq (sub_eq_zero.mp b))
  have d' : dist x s+dist s r = dist x r := by
    have := dist_triangle x r y
    have := dist_triangle x s r
    linarith
  have r1 := betweenRay d' ne n
  have r2 := betweenRay e n1 n2
  have a' : slack u c s x = 0 := by unfold slack at a ⊢;rwa [dist_comm s,dist_comm (u s)]
  have tl' : tilt u c s x ≤ 0 := by
    unfold tilt at tl ⊢;rw [r1,r2,map_neg,inner_neg_neg];exact tl
  have o1 := h.noOut s m x mx (Ne.symm ne) a' (tl'.trans hγ)
  have o2 := h.noOut s m r mr n b (tl.trans hγ)
  unfold levelDir at o1 o2
  rw [r1,map_neg] at o1
  linarith

theorem triangleDot {a b e : Plane} (n : a ≠ b) (m : a ≠ e) :
    2*(dist a b*dist a e*⟪rayDir a b,rayDir a e⟫) = dist a b^2+dist a e^2-dist b e^2 := by
  have h1 := rayScale a b
  have h2 := rayScale a e
  have : dist b e^2 = ‖(a-e)-(a-b)‖^2 := by rw [dist_eq_norm];congr 2;abel
  rw [this,norm_sub_sq_real,← h1,← h2,norm_smul,norm_smul,rayUnit n,rayUnit m,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm]
  simp only [Real.norm_eq_abs,abs_dist,mul_one];ring

/-- no point of `K` is tight with both ends of a zero tilt segment, except on its line -/
theorem Curve.clean (h : Curve u K S c) {s y : Plane} (m : s ∈ S) (tt : TangentTight u K c F[u] s)
    (n : s ≠ y) (sl : slack u c s y = 0) (lv : levelDir u s y ≤ 0) (tl : tilt u c s y ≤ 0) :
    ∀ r ∈ K, slack u c s r = 0 → slack u c y r = 0 → areaSign s y r = 0 := by
  intro r mr a b
  by_contra ne
  have cp := h.cp
  have n1 : s ≠ r := by rintro rfl;exact ne (by simp [areaSign])
  have n2 : y ≠ r := by rintro rfl;exact ne (by simp only [areaSign];ring)
  obtain ⟨T,uT,tT,tan⟩ := tt
  obtain ⟨et,sat⟩ := h.inDir m n sl lv tl
  have i1 : u s ≠ u y := dist_pos.mp ((mul_pos cp (dist_pos.mpr n)).trans_eq (sub_eq_zero.mp sl))
  have i2 : u s ≠ u r := dist_pos.mp ((mul_pos cp (dist_pos.mpr n1)).trans_eq (sub_eq_zero.mp a))
  have ta := tan r mr n1 a
  rw [slackLinear (h.hs.of_le (by simp)) n1 i2] at ta
  have tr := nearRatio cp (h.lev s m) sat T
  have t1 := triangleDot n n1
  have t2 := triangleDot i1 i2
  unfold slack at sl a b
  rw [show dist (u s) (u y) = c*dist s y by linarith,show dist (u s) (u r) = c*dist s r by linarith,
    show dist (u y) (u r) = c*dist y r by linarith] at t2
  have p1 := dist_pos.mpr n
  have p2 := dist_pos.mpr n1
  set t := rayDir s y
  set t' := rayDir s r
  set q := rayDir (u s) (u y)
  set q' := rayDir (u s) (u r)
  have ut : ‖t‖ = 1 := rayUnit n
  have uq : ‖q‖ = 1 := rayUnit i1
  have dq : ⟪q,q'⟫ = ⟪t,t'⟫ := by
    have : dist s y*dist s r*c^2*(⟪q,q'⟫-⟪t,t'⟫) = 0 := by linear_combination t2/2-c^2*t1/2
    have z : dist s y*dist s r*c^2 ≠ 0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left z)
  have f1 := frameDot ut t' t'
  have f2 := frameDot uq q' q'
  rw [real_inner_self_eq_norm_sq,show ‖t'‖ = 1 from rayUnit n1] at f1
  rw [real_inner_self_eq_norm_sq,show ‖q'‖ = 1 from rayUnit i2,dq] at f2
  have g1 := frameDot ut t' T
  have g2 := frameDot uq q' (fderiv ℝ u s T)
  have adj := saturatedAdjoint cp ((jacOp (u := u) s).trans (h.lev s m).le) ut
    (by rw [sat,norm_smul,uq,mul_one,Real.norm_eq_abs,abs_of_pos cp]) T
  rw [sat,real_inner_smul_left] at adj
  have adj' : ⟪q,fderiv ℝ u s T⟫ = c*⟪t,T⟫ := by
    have : c*(⟪q,fderiv ℝ u s T⟫-c*⟪t,T⟫) = 0 := by linear_combination adj
    linarith [(mul_eq_zero.mp this).resolve_left cp.ne']
  have kk : areaSign 0 t t'^2 = areaSign 0 q q'^2 := by linarith
  have k0 : areaSign 0 t t' ≠ 0 := by
    intro e
    refine ne ?_
    have : areaSign s y r = dist s y*dist s r*areaSign 0 t t' := by
      have h1 := rayScale s y
      have h2 := rayScale s r
      have : areaSign 0 (dist s y • t) (dist s r • t') = areaSign s y r := by
        rw [h1,h2];simp only [areaSign,PiLp.sub_apply,PiLp.zero_apply];ring
      rw [← this,areaSmulL,areaSmulR];ring
    rw [this,e,mul_zero]
  have gp := abs_lt.mp (h.gap s m)
  have at0 : areaSign 0 t T = 0 := by
    rw [g1,g2,dq,adj'] at ta
    have e1 : c*(areaSign 0 t t'*areaSign 0 t T) = areaSign 0 q q'*(Y (jacobian u s)*areaSign 0 t T) := by
      rw [tr];linear_combination ta
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp kk with o|o
    · have : (c-Y (jacobian u s))*(areaSign 0 t t'*areaSign 0 t T) = 0 := by rw [← o] at e1;linear_combination e1
      rcases mul_eq_zero.mp this with w|w
      · linarith
      · exact (mul_eq_zero.mp w).resolve_left k0
    · have : (c+Y (jacobian u s))*(areaSign 0 t t'*areaSign 0 t T) = 0 := by
        have o' : areaSign 0 q q' = -areaSign 0 t t' := by linarith
        rw [o'] at e1;linear_combination e1
      rcases mul_eq_zero.mp this with w|w
      · linarith
      · exact (mul_eq_zero.mp w).resolve_left k0
  have neg := (h.tauSpec m).2.2
  rw [← et] at neg
  rcases unitParallel ut uT at0 with w|w <;> rw [w] at tT
  · linarith
  · rw [map_neg] at tT;linarith

/-- every point of `P` is an end of a clean maximal tight segment, at least as long as `L` -/
theorem Inward.segment (h : Inward u K S c γ P P₀ L) (hγ : 0 ≤ γ) (hA : X A ≤ 1) (hp : AffPer A u)
    {s : Plane} (m : s ∈ P) :
    ∃ y, outerPair u K c s y ∧ outerPair u K c y s ∧ L s ≤ dist s y ∧ tilt u c s y ≤ 0 ∧
      ∀ r ∈ K, slack u c s r = 0 → slack u c y r = 0 → areaSign s y r = 0 := by
  have C := h.crv
  have sK := h.P₀K (h.PP m)
  obtain ⟨r,mr,n,sl,lv,tl,e⟩ := h.far s (h.PP m)
  obtain ⟨x,y,o1,o2,d⟩ := maximalSegment C.hs.continuous hA hp C.hc C.hk sK mr n sl
  have xs := h.noBehind hγ m mr n o1.1 o1.2.1 tl o1.2.2.2.1 d
  subst xs
  rw [dist_self,zero_add] at d
  have ray : rayDir x y = rayDir x r ∧ rayDir (u x) (u y) = rayDir (u x) (u r) := by
    obtain ⟨_,_,s3,_⟩ := segmentParts C.hk C.cp o1.1 sK mr o1.2.1 o1.2.2.2.1 (by rw [dist_self,zero_add];exact d)
    by_cases w : r = y
    · subst w;exact ⟨rfl,rfl⟩
    have q := betweenRay (x := x) (s := r) (r := y) d.symm n w
    have q2 : rayDir y x = rayDir y r := by
      have a := (dist_add_dist_eq_iff.mp d.symm).sameRay_vsub_left
      have b := a.inv_norm_smul_eq (vsub_ne_zero.mpr n.symm) (vsub_ne_zero.mpr o1.2.2.1.symm)
      simp only [vsub_eq_sub] at b
      have c1 : rayDir r x = rayDir y x := by unfold rayDir;rw [dist_eq_norm,dist_eq_norm];exact b
      rw [← c1,q,← rayFlip]
    have e1 : rayDir x y = rayDir x r := by rw [rayFlip x y,rayFlip x r,q2,q,rayFlip y r]
    exact ⟨e1,sameImageRay C.cp C.hk o1.2.1 mr o1.2.2.1 n o1.2.2.2.1 sl e1⟩
  have tl' : tilt u c x y ≤ 0 := by unfold tilt at tl ⊢;rwa [ray.1,ray.2]
  have lv' : levelDir u x y ≤ 0 := by unfold levelDir at lv ⊢;rwa [ray.1]
  exact ⟨y,o1,o2,by rw [← e];linarith [dist_nonneg (x := r) (y := y)],tl',
    C.clean (h.P₀S (h.PP m)) (h.tan x m) o1.2.2.1 o1.2.2.2.1 lv' tl'⟩
#print axioms Inward.segment
