import MInC
import LInverse
import LEnvelope
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

theorem Curve.unif (h : Curve u K S c) {E : Type*} [PseudoMetricSpace E] {F : Plane → E}
    (cF : ∀ s ∈ S, ContinuousAt F s) {η : ℝ} (he : 0 < η) :
    ∃ δ > (0:ℝ), ∀ s ∈ S, ∀ x : Plane, dist x s < δ → dist (F x) (F s) < η := by
  have un := h.k.uniformContinuousAt_of_continuousAt F cF (Metric.dist_mem_uniformity he)
  obtain ⟨δ,hd,q⟩ := Metric.mem_uniformity_dist.mp un
  refine ⟨δ,hd,fun s m x d => ?_⟩
  rw [dist_comm];exact q (a := s) (b := x) (by rwa [dist_comm]) m

theorem Curve.tauAt (h : Curve u K S c) (s : Plane) (m : s ∈ S) : ContinuousAt (tauOut u) s :=
  (h.tauSmooth m).continuousAt
theorem Curve.psiAt (h : Curve u K S c) (s : Plane) (m : s ∈ S) : ContinuousAt (psiOut u) s :=
  (((h.sm s m).continuousAt_fderiv (by simp)).clm_apply (h.tauSmooth m).continuousAt).neg

theorem Curve.alphaPos (h : Curve u K S c) {s₀ : Plane} (m₀ : s₀ ∈ S) (g : ArcChart F[u] s₀)
    {w : ℝ} (hw : w ∈ ball (s₀ g.i) g.r) (ms : g.σ w ∈ S) :
    0 < rayAlpha g.σ (tauOut u ∘ g.σ) w := by
  unfold rayAlpha
  refine abs_pos.mpr fun e => ?_
  have ds := ((g.smooth w hw).1.differentiableAt (by simp)).hasDerivAt
  set T := deriv g.σ w
  have hT : T g.i = 1 := by
    have b' : HasDerivAt (fun w => g.σ w g.i) 1 w := by
      refine (hasDerivAt_id' w).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with y m using (g.smooth y m).2.1
    exact (coordDeriv g.i ds).unique b'
  have T0 : 0 < ‖T‖ := by
    have := PiLp.norm_apply_le T g.i
    rw [hT,norm_one] at this;linarith
  have tan : fderiv ℝ F[u] (g.σ w) T = 0 := by
    have a : HasDerivAt (fun w => F[u] (g.σ w)) (fderiv ℝ F[u] (g.σ w) T) w :=
      ((h.sm _ ms).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt w ds
    have b' : HasDerivAt (fun w => F[u] (g.σ w)) 0 w := by
      refine (hasDerivAt_const w (F[u] s₀)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with y m using (g.smooth y m).2.2
    exact a.unique b'
  obtain ⟨u1,_,neg⟩ := h.tauSpec ms
  have z := unitParallel (t := ‖T‖⁻¹ • T) (w := tauOut u (g.σ w))
    (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ T0.ne']) u1 (by
      rw [areaSmulL]
      exact mul_eq_zero_of_right _ e)
  rcases z with z|z <;> rw [z] at neg <;> simp [tan] at neg

theorem Curve.coords (h : Curve u K S c) {s₀ : Plane} (m₀ : s₀ ∈ S) (g : ArcChart F[u] s₀) :
    ∃ ρ > (0:ℝ), ∀ ζ > (0:ℝ), ∃ b > (0:ℝ), ∀ s : Plane, dist s s₀ ≤ ρ → X (jacobian u s) = c →
      ∀ p, dist p s < b → ∃ w r : ℝ, dist w (s g.i) < ζ ∧ |r| < ζ ∧ p = g.σ w + r • tauOut u (g.σ w) := by
  have w₀ : s₀ g.i ∈ ball (s₀ g.i) g.r := mem_ball_self g.hr
  have e₀ : g.σ (s₀ g.i) = s₀ := g.back s₀ (by rw [dist_self];exact g.hr) rfl
  have cs : ContDiffAt ℝ 1 g.σ (s₀ g.i) := (g.smooth _ w₀).1.of_le (by norm_num)
  have ct : ContDiffAt ℝ 1 (tauOut u ∘ g.σ) (s₀ g.i) :=
    ContDiffAt.comp _ (by rw [e₀];exact (h.tauSmooth m₀).of_le (by norm_num)) cs
  obtain ⟨F,eF,_,tF,δ,hd,inv⟩ := rayInverse cs ct (h.alphaPos m₀ g w₀ (by rw [e₀];exact m₀))
  rw [e₀] at tF
  obtain ⟨ρ₁,h₁,b₁⟩ := Metric.isOpen_iff.mp F.open_target s₀ tF
  let ρ := min (ρ₁/2) (min (δ/2) (g.r/2))
  have hρ : 0 < ρ := by have := g.hr;positivity
  refine ⟨ρ,hρ,?_⟩
  intro ζ hζ
  have sub : closedBall s₀ (ρ₁/2) ⊆ F.target := (closedBall_subset_ball (by linarith)).trans b₁
  have k : IsCompact (closedBall s₀ (ρ₁/2)) := isCompact_closedBall _ _
  have un := k.uniformContinuousAt_of_continuousAt F.symm
    (fun x m => (F.continuousOn_symm.continuousAt (F.open_target.mem_nhds (sub m)))) (Metric.dist_mem_uniformity hζ)
  obtain ⟨b,hb,q⟩ := Metric.mem_uniformity_dist.mp un
  refine ⟨min b (ρ₁/2),by positivity,?_⟩
  intro s ds ls p dp
  have l1 : ρ ≤ ρ₁/2 := min_le_left _ _
  have l2 : ρ ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : ρ ≤ g.r/2 := (min_le_right _ _).trans (min_le_right _ _)
  have es : g.σ (s g.i) = s := g.back s (by have := g.hr;linarith) (ls.trans (h.lev _ m₀).symm)
  have a := inv (s g.i) 0 (by have := coordDist s s₀ g.i;linarith) (by rw [abs_zero];exact hd.le)
  rw [zero_smul,add_zero,es] at a
  have pT : p ∈ F.target := b₁ (mem_ball.mpr (by
    have := dist_triangle p s s₀
    have := dp.trans_le (min_le_right _ _)
    linarith))
  have c1 := q (a := s) (b := p) (by rw [dist_comm];exact dp.trans_le (min_le_left _ _)) (mem_closedBall.mpr (ds.trans l1))
  change dist (F.symm s) (F.symm p) < ζ at c1
  rw [a.2,dist_comm] at c1
  have i0 := (coordDist (F.symm p) (pair (s g.i) 0) 0).trans_lt c1
  have i1 := (coordDist (F.symm p) (pair (s g.i) 0) 1).trans_lt c1
  refine ⟨F.symm p 0,F.symm p 1,by simpa [pair] using i0,by simpa [pair,Real.dist_eq] using i1,?_⟩
  have := F.right_inv pT
  rw [eF] at this
  exact this.symm

/-- comparison of the ray coordinate `r` with the own-direction depth `d` -/
theorem Curve.compare (h : Curve u K S c) {ζ : ℝ} (hζ : 0 < ζ) : ∃ δ > (0:ℝ), ∀ s ∈ S,
    ∀ x y t τ : Plane, ∀ d r : ℝ, 0 < d → dist x s < δ → dist y s < δ → X (jacobian u x) = c →
      X (jacobian u y) = c → dist t (tauOut u s) < δ → dist τ (tauOut u s) < δ → |r| < δ →
      X (jacobian u (y+r • τ)) < c → x+d • t = y+r • τ → 0 < r ∧ r ≤ (1+ζ)*d := by
  obtain ⟨m,hm,sl⟩ := h.slope
  obtain ⟨M,hM,nb⟩ := h.normBound
  let e := min (m/4) (m*ζ/(16*(1+ζ)))
  have he : 0 < e := by positivity
  obtain ⟨δ,hd,lin⟩ := nearLinear (f := F[u]) h.k h.sm he
  refine ⟨min (δ/4) (min 1 (e/(M+1))),by positivity,?_⟩
  intro s ms x y t τ d r dpos dx dy lx ly dt dτ hr low eq
  have l1 : min (δ/4) (min 1 (e/(M+1))) ≤ δ/4 := min_le_left _ _
  have l2 : min (δ/4) (min 1 (e/(M+1))) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : min (δ/4) (min 1 (e/(M+1))) ≤ e/(M+1) := (min_le_right _ _).trans (min_le_right _ _)
  have ψ := sl s ms
  have uτ := (h.tauSpec ms).1
  have e1 : e ≤ m/4 := min_le_left _ _
  have near (v : Plane) (hv : dist v (tauOut u s) < min (δ/4) (min 1 (e/(M+1)))) :
      ‖v‖ ≤ 2 ∧ |fderiv ℝ F[u] s (v-tauOut u s)| ≤ e := by
    have n1 := norm_add_le (v-tauOut u s) (tauOut u s)
    rw [sub_add_cancel,uτ,← dist_eq_norm] at n1
    have b := (fderiv ℝ F[u] s).le_opNorm (v-tauOut u s)
    rw [Real.norm_eq_abs,← dist_eq_norm] at b
    refine ⟨by linarith,b.trans ((mul_le_mul_of_nonneg_right (nb s ms) dist_nonneg).trans ?_)⟩
    have := (hv.trans_le l3).le
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := v) (y := tauOut u s)]
  obtain ⟨nt,ft⟩ := near t dt
  obtain ⟨nτ,fτ⟩ := near τ dτ
  have rpos : 0 < r := by
    by_contra! w
    have r2 : |r| = -r := abs_of_nonpos w
    have nn : dist (y+r • τ) y ≤ 2*|r| := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      nlinarith [abs_nonneg r]
    have a := lin s ms (y+r • τ) y (by
      have := dist_triangle (y+r • τ) y s
      linarith) (by linarith)
    rw [add_sub_cancel_left,map_smul,smul_eq_mul] at a
    simp only [ly] at a
    have a1 := (abs_le.mp a).1
    have a2 : fderiv ℝ F[u] s τ ≤ -(m-e) := by
      rw [map_sub] at fτ;linarith [(abs_le.mp fτ).2]
    have a3 := mul_le_mul_of_nonneg_left a2 (neg_nonneg.mpr w)
    nlinarith
  refine ⟨rpos,?_⟩
  have xy : x-y = r • τ-d • t := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm _ y,eq]
  have a := lin s ms x y (by linarith) (by linarith)
  simp only [lx,ly] at a
  rw [sub_self,zero_sub,abs_neg,dist_eq_norm,xy] at a
  have nn : ‖r • τ-d • t‖ ≤ 2*r+2*d := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos rpos,abs_of_pos dpos]
    nlinarith
  have a' := (abs_le.mp (a.trans (mul_le_mul_of_nonneg_left nn he.le))).1
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at a'
  rw [map_sub] at ft fτ
  have f1 := mul_le_mul_of_nonneg_left (abs_le.mp fτ).2 rpos.le
  have f2 := mul_le_mul_of_nonneg_left (abs_le.mp ft).1 dpos.le
  have q0 := mul_pos he (add_pos rpos dpos)
  have k1 : -(fderiv ℝ F[u] s (tauOut u s))*(r-d) ≤ 3*e*(r+d) := by linarith
  have key : m*(r-d) ≤ 4*e*(r+d) := by
    by_cases o : r ≤ d
    · have := mul_nonneg hm.le (sub_nonneg.mpr o)
      linarith
    · have := mul_le_mul_of_nonneg_right ψ (sub_nonneg.mpr (not_le.mp o).le)
      linarith
  by_contra! w
  have e2 : e ≤ m*ζ/(16*(1+ζ)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at e2
  have e3 : d < r/(1+ζ) := by rw [lt_div_iff₀ (by positivity)];linarith
  have e4 : r+d ≤ 2*r := by nlinarith only [w,hζ,dpos,mul_pos hζ dpos]
  have e5 : 4*e*(r+d) ≤ 8*e*r := by nlinarith only [mul_pos he rpos,e4,he]
  have e6 : r*ζ/(1+ζ) < r-d := by
    have : r*ζ/(1+ζ) = r-r/(1+ζ) := by field_simp;ring
    linarith
  have e7 := mul_lt_mul_of_pos_left e6 hm
  have e8 : 8*e*r ≤ m*(r*ζ/(1+ζ))/2 := by
    rw [mul_div_assoc',div_div,le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right e2 rpos.le
    have : 8*e*r*((1+ζ)*2) = e*(16*(1+ζ))*r := by ring
    linarith
  have e9 : 0 < m*(r*ζ/(1+ζ)) := by positivity
  linarith
#print axioms Curve.alphaPos
#print axioms Curve.coords
#print axioms Curve.compare
