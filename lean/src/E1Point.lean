import E1Psi
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 2000000 in
theorem coordinatePoint8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {a B m g r : ℝ} (HAB : a ≤ B) (ha : 1 < a) (hm : 0 < m) (hg : 0 < g) (hr : 0 < r)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) :
    let f := fun x => X (jacobian u x)
    ∀ᶠ C : ℝ in atTop, ∀ᶠ Λ : ℝ in atTop, ∃ δ > (0:ℝ),
    ∀ c ∈ Icc a B, ∀ p ∈ cell, ∀ R ∈ Ioo (0:ℝ) δ, f p < c → c-f p ≤ R^2 →
    Λ*R < alpha8 u (closest8 f c p) →
    ∀ v e : Plane, ‖v‖ = 1 → ‖fderiv ℝ u p v‖ = f p → ‖e‖ = 1 → dist e v ≤ (C+1)*R →
    ∃ (s : Plane) (o : Bool), f s = c ∧
      p = s + (if o then dist p s else -dist p s) • e ∧
      m*alpha8 u s ≤ psi8 u s ∧ psi8 u s ≤ C*alpha8 u s ∧
      |c-f p-psi8 u s*dist p s| ≤ psi8 u s*dist p s/10 ∧
      dist p s ≤ C*R/Λ ∧ dist p s ≤ C*alpha8 u s/Λ^2 ∧ Λ*R/2 ≤ alpha8 u s := by
  intro f
  have hf : Continuous f := Xc.comp (jacSmooth (hs.of_le (by simp)))
  let T := closedBall (0 : Plane) 3 ∩ f ⁻¹' Icc (a-r/2) B
  have k : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hf)
  have gap (p) (i : p ∈ T) : |Y (jacobian u p)| < X (jacobian u p) := by
    have l : a-r/2 ≤ f p := i.2.1
    have j : f p ≤ B := i.2.2
    by_cases h : a ≤ f p
    · have w := N1 (f p) ⟨h,j⟩ p (by change |f p-f p| < r;simpa using hr)
      unfold f at w;linarith
    · by_cases ab : a ≤ B
      · have w := N1 a ⟨le_rfl,ab⟩ p (by change |f p-a| < r;rw [abs_lt];constructor <;> linarith)
        linarith
      · exact False.elim (ab HAB)
  have smooth : ∀ p ∈ T, ContDiffAt ℝ 2 f p := fun p j => levelSmoothTwo hs (gap p j)
  obtain ⟨L,l⟩ := psiLip8 hs k gap
  obtain ⟨A,hA,al⟩ := alphaLip8 hs ha hm hg hr N1 N2
  obtain ⟨d,hd,K,hK,quad⟩ := quadraticError k smooth
  obtain ⟨M,bound⟩ := k.exists_bound_of_continuousOn (f := fderiv ℝ f)
    (fun p j => ((smooth p j).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (8/m)] with C big cm
  have cp : 0 < C := lt_of_lt_of_le (by positivity) cm
  let W := C*(C+1)+(L:ℝ)*(1+2/m)+K
  filter_upwards [eventually_ge_atTop (100*W/m),eventually_ge_atTop (4/m),
    eventually_ge_atTop (2*A*(1+2/m))] with Λ wide lw aw
  have hl : 0 < Λ := lt_of_lt_of_le (by positivity) lw
  refine ⟨min (min d 1) (min (m/2) (r/2)),by positivity,?_⟩
  intro c hc p i R j b upper high v e hv top he ev
  obtain ⟨j₁,j₂⟩ := lt_min_iff.mp j.2
  obtain ⟨rd,one⟩ := lt_min_iff.mp j₁
  obtain ⟨rm,rr⟩ := lt_min_iff.mp j₂
  have rp := j.1
  have gr : c-f p ≤ R := upper.trans (by nlinarith)
  have p₂ : ‖p‖ ≤ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),nsq]
    obtain ⟨a₁,b₁⟩ := i 0
    obtain ⟨a₂,b₂⟩ := i 1
    nlinarith
  have pt : p ∈ T := ⟨by simpa [mem_closedBall] using p₂.trans (by norm_num : (2:ℝ) ≤ 3),
    show f p ∈ Icc (a-r/2) B from ⟨by linarith [hc.1],by linarith [hc.2]⟩⟩
  let n := closest8 f c p
  obtain ⟨lev,cl,_⟩ := distance8 hf hm (c := c) (r := r)
    (fun z h => ⟨(levelSmoothTwo hs (show |Y (jacobian u z)| < X (jacobian u z) by
      linarith [N1 c hc z h])).differentiableAt (by norm_num),N2 c hc z h⟩) b.le (by linarith)
  have near : dist p n ≤ 2/m*R := cl.trans (by rw [div_mul_eq_mul_div];gcongr)
  have onBand (x) (z : f x = c) (h : dist p x ≤ 1) : x ∈ band8 u c ∧ x ∈ T ∧
      m*alpha8 u x ≤ psi8 u x ∧ psi8 u x ≤ C*alpha8 u x := by
    have ball : x ∈ closedBall (0:Plane) 3 := by
      rw [mem_closedBall]
      have tri := dist_triangle x p 0
      rw [dist_comm x p,dist_zero_right p] at tri
      linarith
    have xt : x ∈ T := ⟨ball,show f x ∈ Icc (a-r/2) B by
      rw [z];exact ⟨by linarith [hc.1],hc.2⟩⟩
    have y := N2 c hc x (by change |f x-c| < r;rw [z];simpa using hr)
    have nn : 0 ≤ alpha8 u x := abs_nonneg _
    rw [psiScale8 x (hm.trans_le y)]
    exact ⟨⟨ball,z⟩,xt,mul_le_mul_of_nonneg_right y nn,
      mul_le_mul_of_nonneg_right ((bound x xt).trans big) nn⟩
  obtain ⟨nb,nt,nl,_⟩ := onBand n lev (near.trans (by rw [div_mul_eq_mul_div,div_le_iff₀ hm];linarith))
  let t := |fderiv ℝ f p e|
  have approx (s) (st : s ∈ T) (ds : dist p s ≤ (1+2/m)*R) :
      |t-psi8 u s| ≤ m*Λ*R/100 := by
    have x : |t-psi8 u p| ≤ C*((C+1)*R) :=
      (psiAxis8 (e := e) (gap p pt) hv top).trans
        (mul_le_mul ((bound p pt).trans big) ev dist_nonneg cp.le)
    have y := l.dist_le_mul p pt s st
    rw [Real.dist_eq] at y
    have z := y.trans (mul_le_mul_of_nonneg_left ds L.coe_nonneg)
    have w := (div_le_iff₀ hm).mp wide
    unfold W at w
    linarith [abs_sub_le t (psi8 u p) (psi8 u s),mul_le_mul_of_nonneg_right w rp.le,
      mul_pos hK rp]
  have dr : 4/m*R/Λ ≤ R := (div_le_iff₀ hl).mpr (by rw [mul_comm R];gcongr)
  apply coordinates8 hf he b hm hK.le rp hl cm upper
  · intro x h
    exact quad p pt x ((h.trans dr).trans_lt rd)
  · have ap := approx n nt (near.trans (by linarith))
    change Λ*R < alpha8 u n at high
    linarith [(abs_le.mp ap).1,mul_lt_mul_of_pos_left high hm,show 0 < m*Λ*R by positivity]
  · have w := (div_le_iff₀ hm).mp wide
    unfold W at w
    have l₁ : 0 ≤ C*(C+1) := by positivity
    have l₂ : 0 ≤ (L:ℝ)*(1+2/m) := by positivity
    exact (mul_le_mul_of_nonneg_left dr hK.le).trans (by
      linarith [mul_le_mul_of_nonneg_right (show 100*K ≤ Λ*m by linarith) rp.le])
  · intro s z h
    obtain ⟨sb,st,y⟩ := onBand s z ((h.trans dr).trans one.le)
    have ds : dist p s ≤ (1+2/m)*R := (h.trans dr).trans (by linarith [show 0 < 2/m*R by positivity])
    refine ⟨?_,y.1,y.2,approx s st ds⟩
    have distns : dist n s ≤ (1+2/m)*R := by linarith [dist_triangle_left n s p]
    change Λ*R < alpha8 u n at high
    linarith [al c hc n nb s sb,mul_le_mul_of_nonneg_left distns hA,
      mul_le_mul_of_nonneg_right aw rp.le]
#print axioms coordinatePoint8
