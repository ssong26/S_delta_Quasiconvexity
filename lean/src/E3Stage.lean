import PairToward8
import ScaleHits8
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal
noncomputable section
namespace Morrey

set_option maxHeartbeats 6000000 in
theorem E3proof {u : Plane → Plane} {A : Mat} (hs : ContDiff ℝ ∞ u) (haX : X A ≤ 1) (per : AffPer A u)
    {a B m g r : ℝ} (HAB : a ≤ B) (ha : 1 < a) (hm : 0 < m) (hg : 0 < g) (hr : 0 < r)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
    ∀ᶠ om in 𝓝[>] (0:ℝ), ∀ᶠ om₂ in 𝓝[>] (0:ℝ), ∃ H > (0:ℝ), ∀ᶠ C₀ : ℝ in atTop,
    ∀ γ β : ℝ, γ ≤ 1 → β < r → ∃ δ > (0:ℝ), ∀ c ∈ Icc a B, ∀ K, allowed u c K →
    (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε ∈ Ioo (0:ℝ) δ,
    ∀ (ρ : Measure Plane) [IsFiniteMeasure ρ] (π : Plane → Plane) (side : Plane → Bool)
      (axis : Plane → Plane) (P : ℕ → ℕ → Set (Plane × Plane)) (I : ℕ → Finset Plane),
      (∀ i j, IsSigmaCompact {s | (i,j) ∈ hits8 P π side true s}) →
      (∀ i j, ∀ z ∈ P i j, let p := z.1; let s := π p
        z ∈ class8 u c ε β γ C₀ Λ K (alpha8 u) (closest8 (fun x => X (jacobian u x)) c) i j ∧
        axis p ∈ I i ∧ ‖axis p‖ = 1 ∧ dist (axis p) (rayDir p z.2) ≤ η*Real.sqrt (dy8 i) ∧
        projection8 (axis p) (side p) p s ∧ s ∈ band8 u c ∧
        m*alpha8 u s ≤ psi8 u s ∧ psi8 u s ≤ C*alpha8 u s ∧
        |gap8 u c p-psi8 u s*dist p s| ≤ psi8 u s*dist p s/10 ∧
        dist p s ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p s ≤ C*alpha8 u s/Λ^2 ∧
        Λ*Real.sqrt (dy8 i)/2 ≤ alpha8 u s) →
      Integrable (mass8 P π side true) ρ ∧
      (∀ s, Summable (fun ij : hits8 P π side true s => dy8 ij.val.2/dy8 ij.val.1) ∧
        mass8 P π side true s ≤ H) ∧
      (∀ i j i' j', ∀ z ∈ P i j, ∀ z' ∈ P i' j', side z.1 = true → side z'.1 = true →
        π z.1 = π z'.1 → dist z'.1 (π z.1) ≤ om*dist z.1 (π z.1) →
        om₂*tilt u c z.1 z.2*dist z.1 (π z.1)^2 < tilt u c z'.1 z'.2*dist z'.1 (π z.1)^2) := by
  let f := fun x => X (jacobian u x)
  have hf : Continuous f := Xc.comp (jacSmooth (hs.of_le (by simp)))
  have level (c) (hc : c ∈ Icc a B) (s) (lev : s ∈ band8 u c) : |X (jacobian u s)-c| < r := by
    rw [show X (jacobian u s) = c from lev.2,sub_self,abs_zero];exact hr
  have N (c) (hc : c ∈ Icc a B) (s) (lev : s ∈ band8 u c) : |Y (jacobian u s)| < c := by
    have h := N1 c hc s (level c hc s lev)
    rw [show X (jacobian u s) = c from lev.2] at h
    linarith
  let T := closedBall (0 : Plane) 3 ∩ f ⁻¹' Icc a B
  have compact : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hf)
  have smooth : ∀ p ∈ T, ContDiffAt ℝ 2 f p :=
    fun p i => levelSmoothTwo hs (N (f p) i.2 p ⟨i.1,rfl⟩)
  obtain ⟨δ,hd,M,hM,quad⟩ := quadraticError compact smooth
  have sm : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.mp hs).2
  obtain ⟨k₀,hk₀,J,hJ,qF⟩ := quadraticError (f := fderiv ℝ u) compactCell
    (fun _ _ => (sm.of_le (by simp) : ContDiff ℝ 2 (fderiv ℝ u)).contDiffAt)
  let k := min k₀ (min (δ/2) (m/(10*M)))
  have hk : 0 < k := by unfold k; positivity
  have kl : k ≤ k₀ := min_le_left _ _
  obtain ⟨kd,km⟩ := le_min_iff.mp (show k ≤ min (δ/2) (m/(10*M)) from min_le_right _ _)
  have mk : 10*M*k ≤ m := by linarith [(le_div_iff₀ (by positivity : 0 < 10*M)).mp km]
  obtain ⟨P₁,h₁,bd₁⟩ := globalBend hs per
  let P₀ := max P₁ J
  have hP : 0 < P₀ := lt_max_of_lt_left h₁
  have bd (x) := (bd₁ x).trans (le_max_left P₁ J)
  obtain ⟨Z,hZ,b₁⟩ := B1proof hs
  obtain ⟨R₀,hR,far⟩ := farMargin hs.continuous haX per ha
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (Real.sqrt (12/g))] with C cp cg
  have big : 12 ≤ g*C^2 := by rw [mul_comm];exact (div_le_iff₀ hg).mp (Real.sqrt_le_iff.mp cg).2
  obtain ⟨N,hN,np,nc,cs,cv⟩ : ∃ N : ℝ, 1 ≤ N ∧ 2*P₀ ≤ N ∧
      2+C+12/g*P₀ ≤ N-2 ∧ Real.sqrt (2*B) ≤ N ∧ max B Z ≤ N := by
    obtain ⟨n,u,v,w,x,y⟩ := ((eventually_ge_atTop (1:ℝ)).and
      ((eventually_ge_atTop (2*P₀)).and ((eventually_ge_atTop (4+C+12/g*P₀)).and
      ((eventually_ge_atTop (Real.sqrt (2*B))).and (eventually_ge_atTop (max B Z)))))).exists
    exact ⟨n,u,v,by linarith,x,y⟩
  have npos : 0 < N := by linarith
  filter_upwards [eventually_ge_atTop R₀] with R rr
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT (by positivity : 0 < 1/(1024*N^2))] with η eh et
  have ep := eh.1
  have tiny : 1024*N^2*η ≤ 1 := by linarith [(lt_div_iff₀ (by positivity : 0 < 1024*N^2)).mp et.2]
  filter_upwards [eventually_ge_atTop (2*C),eventually_ge_atTop (20:ℝ),
    eventually_ge_atTop (Real.sqrt (2*C/k)),eventually_ge_atTop (64*N*C),
    eventually_gt_atTop (4*N)] with Λ hΛ wide sc wl wl'
  have lp : 0 < Λ := by linarith
  have scale : 2*C ≤ k*Λ^2 := by rw [mul_comm k];exact (div_le_iff₀ hk).mp (Real.sqrt_le_iff.mp sc).2
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2),Ioo_mem_nhdsGT (by positivity : 0 < η/N)] with om wo w₀
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < η^2/N^2)] with om₂ wo₂
  obtain ⟨B₁,bp,sum⟩ := hitsEstimate8 wo.1 zero_lt_one wo₂.1
  refine ⟨B₁,bp,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.sqrt (64*R*C))] with C₀ h₀ en
  intro γ β γ₁ hr'
  refine ⟨min ((a-1)/2) (1/16),lt_min (by linarith) (by norm_num),?_⟩
  intro c hc K hK reg ε he ρ _ π side axis P I meas sel
  have pos := he.1
  obtain ⟨ee,small⟩ := lt_min_iff.mp he.2
  have ec : ε < c := by linarith [hc.1]
  let t := fun z : Plane × Plane => tilt u c z.1 z.2
  have pair : ∀ i j i' j', ∀ z ∈ P i j, ∀ z' ∈ P i' j', side z.1 = true → side z'.1 = true →
        π z.1 = π z'.1 → dist z'.1 (π z.1) ≤ om*dist z.1 (π z.1) →
        om₂*t z*dist z.1 (π z.1)^2 < t z'*dist z'.1 (π z.1)^2 := by
    intro i j i' j' z hz z' hz' o o' eq close
    obtain ⟨p,_,_,dir,proj,lev,lo,hi,err,rad,near,al⟩ := sel i j z hz
    obtain ⟨p',_,_,dir',proj',lev',lo',hi',err',rad',near',al'⟩ := sel i' j' z' hz'
    rw [o] at proj
    rw [o',← eq] at proj'
    rw [← eq] at lev' lo' hi' err' rad' near' al'
    have gap (y : Plane × Plane) (hy : y ∈ pairs8 u c ε β K) :
        g ≤ X (jacobian u y.1)-|Y (jacobian u y.1)| := by
      apply N1 c hc
      have j : c-β < X (jacobian u y.1) := lt_of_not_ge hy.1.1.2
      rw [abs_lt];constructor <;> linarith [reg _ hy.1.1.1.1]
    have lr : dist z.1 z.2 ≤ R := by
      by_contra! h
      have v := far _ _ (rr.trans h.le)
      have sl := p.1.2.2
      unfold slack at sl
      nlinarith [hc.1,dist_nonneg (x := z.1) (y := z.2)]
    have cn := hc.2
    have thin : C₀*Real.sqrt ε < gap8 u c z.1 := lt_of_not_ge p.2.1
    have low : 4*ε ≤ tilt u c z.1 z.2 := by
      have v : 4*ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith)
      exact le_trans (by nlinarith [Real.sqrt_nonneg ε] : 4*ε ≤ gap8 u c z.1) (gapTilt8 ec _ p.1)
    have bl := (b₁ ec reg z p.1 low (p.2.2.1.le.trans γ₁)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans cv) dist_nonneg)
    refine pairToward8 pos small ec h₀ hm cp lp eh.2.le hΛ wide scale hk (by linarith : k < δ)
      hM mk hs (pos.trans ec) hK reg hP bd hg big hN np nc
      ((Real.sqrt_le_sqrt (by linarith : 2*c ≤ 2*B)).trans cs)
      (cn.trans ((le_max_left _ _).trans cv)) (Real.sqrt_le_iff.mp en).2 wl wl'
      p dir proj lev lo hi err rad near al p' dir' proj' lev' lo' hi' err' rad' near' al'
      (gap _ p.1) (gap _ p'.1) lr bl ep tiny
      (by linarith [(lt_div_iff₀ npos).mp w₀.2]) wo.2.le
      ((lt_div_iff₀ (pow_pos npos 2)).mp wo₂.2).le close ?_ ?_
    · intro x hx
      have al₁ : alpha8 u (π z.1) ≤ 1 := by
        have t := N2 c hc _ (level c hc _ lev)
        have unit : ‖topRay8 u (π z.1)‖ ≤ 1 := by
          unfold topRay8
          split
          · next e => exact e.choose_spec.1.le
          · simp
        apply le_of_mul_le_mul_left _ (hm.trans_le t)
        rw [mul_one,← psiScale8 (u := u) _ (hm.trans_le t)]
        exact ((fderiv ℝ f (π z.1)).le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) unit)
      have d₁ : 2*dist z.1 (π z.1) ≤ k := by
        apply le_of_mul_le_mul_right _ (pow_pos lp 2)
        linarith [(le_div_iff₀ (pow_pos lp 2)).mp near,mul_le_mul_of_nonneg_left al₁ cp.le]
      exact (qF _ p.1.1.2 x (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_right P₁ J) (sq_nonneg _))
    · exact quad _ ⟨lev.1,show f (π z.1) ∈ Icc a B by rw [show f (π z.1) = c from lev.2];exact hc⟩
  have h := sum P π side true ρ (gap8 u c) t (psi8 u) meas
    (fun i j z hz => by
      obtain ⟨p,_,_,_,_,_,_,_,err,_⟩ := sel i j z hz
      exact ⟨gapTilt8 ec _ p.1,p.2.2.2.2.1,p.2.2.2.1,err⟩)
    (fun i j k l z hz v hv o o' e d => pair i j k l z hz v hv o o' e d)
  exact ⟨h.1,h.2,pair⟩
#print axioms E3proof
