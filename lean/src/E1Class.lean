import E1Candidates
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 2000000 in
theorem pointClass8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {a B m g r : ℝ} (HAB : a ≤ B) (ha : 1 < a) (hm : 0 < m) (hg : 0 < g) (hr : 0 < r)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) :
    let f := fun x => X (jacobian u x)
    ∀ᶠ C : ℝ in atTop, ∀ᶠ Λ : ℝ in atTop, ∃ δ > (0:ℝ),
    ∀ c ∈ Icc a B, ∀ p ∈ cell, ∀ R ∈ Ioo (0:ℝ) δ, f p < c → c-f p ≤ R^2 →
    (p ∈ above8 u c (Λ*R) ↔ Λ*R < alpha8 u (closest8 f c p)) ∧
    (Λ*R < alpha8 u (closest8 f c p) →
    ∀ v e : Plane, ‖v‖ = 1 → ‖fderiv ℝ u p v‖ = f p → ‖e‖ = 1 → dist e v ≤ (C+1)*R →
    ∃ (s : Plane) (o : Bool), s ∈ band8 u c ∧ projection8 e o p s ∧ dist p s ≤ R ∧
      m*alpha8 u s ≤ psi8 u s ∧ psi8 u s ≤ C*alpha8 u s ∧
      |c-f p-psi8 u s*dist p s| ≤ psi8 u s*dist p s/10 ∧
      dist p s ≤ C*R/Λ ∧ dist p s ≤ C*alpha8 u s/Λ^2 ∧ Λ*R/2 ≤ alpha8 u s ∧
      ∀ y ∈ band8 u c, ∀ o', projection8 e o' p y → dist p y ≤ R → y = s) := by
  intro f
  have hf : Continuous f := Xc.comp (jacSmooth (hs.of_le (by simp)))
  let T := closedBall (0 : Plane) 3 ∩ f ⁻¹' Icc a B
  have k : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hf)
  have sm : ∀ c ∈ Icc a B, ∀ p, |f p-c| < r → ContDiffAt ℝ 2 f p := by
    intro c hc p j
    exact levelSmoothTwo hs (by linarith [N1 c hc p j])
  have smooth : ∀ s ∈ T, ContDiffAt ℝ 2 f s := fun s i => sm _ i.2 s (by simpa using hr)
  obtain ⟨d,hd,t⟩ := strictFoot8 k smooth hm
    (fun s i => N2 _ i.2 s (by change |f s-f s| < r;simpa using hr))
  obtain ⟨d₀,h₀,K,hK,quad⟩ := quadraticError k smooth
  filter_upwards [coordinatePoint8 hs HAB ha hm hg hr N1 N2,eventually_gt_atTop (0:ℝ)] with C h cp
  filter_upwards [h,eventually_ge_atTop C,eventually_ge_atTop (10*K/m)] with Λ h₁ cl lk
  have lp := cp.trans_le cl
  obtain ⟨d₁,h₁,pt⟩ := h₁
  refine ⟨min (min (min d₁ 1) r) (min (d₀/2) (min d 1*m/2)),by positivity,?_⟩
  intro c hc p ip R j b upper
  obtain ⟨j₁,j₂⟩ := lt_min_iff.mp j.2
  obtain ⟨i₁,i₂⟩ := lt_min_iff.mp j₁
  obtain ⟨r₁,one⟩ := lt_min_iff.mp i₁
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp j₂
  have rp := j.1
  have gr : c-f p ≤ R := upper.trans (by nlinarith)
  have p₂ : ‖p‖ ≤ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),nsq]
    obtain ⟨a₁,b₁⟩ := ip 0
    obtain ⟨a₂,b₂⟩ := ip 1
    nlinarith
  have loc (x) (z : f x = c) (h : dist p x ≤ 1) : x ∈ band8 u c ∧ x ∈ T := by
    have q : x ∈ closedBall (0:Plane) 3 := by
      rw [mem_closedBall]
      have tri := dist_triangle x p 0
      rw [dist_comm x p,dist_zero_right p] at tri
      linarith
    exact ⟨⟨q,z⟩,q,show f x ∈ Icc a B by rw [z];exact hc⟩
  let n := closest8 f c p
  obtain ⟨lev,hx,l⟩ := distance8 hf hm (c := c) (r := r)
    (fun z v => ⟨(sm c hc z v).differentiableAt (by norm_num),N2 c hc z v⟩) b.le (by linarith)
  have near : dist p n < min d 1 := hx.trans_lt ((div_lt_iff₀ hm).mpr (by linarith))
  obtain ⟨nb,nt⟩ := loc n lev (lt_min_iff.mp near).2.le
  have w := t n nt p (lt_min_iff.mp near).1 (by rw [show f n = c from lev];exact l)
  rw [show f n = c from lev] at w
  refine ⟨aboveIff8 nb l w,?_⟩
  intro high v e hv top he ev
  obtain ⟨s,o,es,line,y,z,err,dr,da,al⟩ :=
    pt c hc p ip R ⟨rp,r₁⟩ b upper high v e hv top he ev
  have ds : dist p s ≤ R := dr.trans ((div_le_iff₀ lp).mpr (by rw [mul_comm R];gcongr))
  obtain ⟨sb,st⟩ := loc s es (ds.trans one.le)
  refine ⟨s,o,sb,line,ds,y,z,err,dr,da,al,?_⟩
  intro x xb o' xline dx
  apply uniqueRay8 he (a := if o then dist p s else -dist p s)
    (b := if o' then dist p x else -dist p x) (R := R) _ _ line xline
    (show f x = f s from Eq.trans xb.2 es.symm) hK.le
    (fun x h => quad _ st x (by linarith))
  · change f s = c at es
    change |c-f p-psi8 u s*dist p s| ≤ _ at err
    rw [es]
    have dp : 0 < dist p s := dist_pos.mpr (by rintro rfl;linarith)
    have v₁ : 5*K*R ≤ psi8 u s := by
      linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp lk) rp.le,
        mul_le_mul_of_nonneg_left al hm.le]
    linarith [(abs_le.mp err).1,mul_le_mul_of_nonneg_right v₁ dp.le,
      show 0 < K*R*dist p s by positivity]
  · split <;> simpa [abs_of_nonneg dist_nonneg] using ds
  · split <;> simpa [abs_of_nonneg dist_nonneg] using dx
#print axioms pointClass8
