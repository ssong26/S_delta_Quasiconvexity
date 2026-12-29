import KSlope
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Morrey

theorem uniformLevelGrowth {f : Plane → ℝ} {S : Set Plane} (k : IsCompact S)
    (smooth : ∀ s ∈ S, ContDiffAt ℝ 1 f s) {η : ℝ} (he : 0 < η) :
    ∃ δ > (0:ℝ), ∀ s ∈ S, ∀ x : Plane, dist x s < δ → ∀ t : Plane, ‖t‖ = 1 →
      ∀ r ∈ Ioo (0:ℝ) δ, ∀ t₀ : Plane,
        (-fderiv ℝ f s t₀ - ‖fderiv ℝ f s‖*dist t t₀ - η)*r ≤ f x - f (x+r • t) := by
  let P := fun δ : ℝ => fun s : Plane => ∀ x : Plane, dist x s < δ → ∀ t : Plane, ‖t‖ = 1 →
      ∀ r ∈ Ioo (0:ℝ) δ, ∀ t₀ : Plane,
        (-fderiv ℝ f s t₀ - ‖fderiv ℝ f s‖*dist t t₀ - η)*r ≤ f x - f (x+r • t)
  have h : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ s ∈ S, P δ s := by
    apply k.eventually_forall_of_forall_eventually
    intro s m
    obtain ⟨d,hd,l⟩ := levelGrowth (smooth s m) (half_pos he)
    have a := (smooth s m).continuousAt_fderiv one_ne_zero
    have g : ContinuousAt (fun z : ℝ × Plane => fderiv ℝ f z.2) (0,s) :=
      a.comp continuousAt_snd
    filter_upwards [g.eventually (ball_mem_nhds _ (half_pos he)),
      ball_mem_nhds ((0:ℝ),s) (half_pos hd)] with z v w
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at w
    intro x hx t ht r mr t₀
    have b := l x (by linarith [dist_triangle x z.2 s,(abs_lt.mp w.1).2,w.2]) t ht r
      ⟨mr.1,by linarith [mr.2,(abs_lt.mp w.1).2]⟩ t
    rw [dist_self,mul_zero,sub_zero] at b
    have c := (fderiv ℝ f z.2 - fderiv ℝ f s).le_opNorm t
    rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs,ht,mul_one,← dist_eq_norm] at c
    have u : dist (fderiv ℝ f z.2) (fderiv ℝ f s) < η/2 := v
    have e := (fderiv ℝ f z.2).le_opNorm (t-t₀)
    rw [map_sub,Real.norm_eq_abs,← dist_eq_norm] at e
    refine le_trans (mul_le_mul_of_nonneg_right ?_ mr.1.le) b
    linarith [(abs_le.mp c).1,(abs_le.mp e).2]
  obtain ⟨δ,a,b⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  exact ⟨δ,b,a⟩

theorem inwardEstimate {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s))
    {η : ℝ} (he : 0 < η) :
    let f := fun x => X (jacobian u x)
    ∃ δ > (0:ℝ), ∀ s ∈ S, ∀ x : Plane, dist x s < δ →
      ∀ t : Plane, ‖t‖ = 1 → ∀ d ∈ Ioo (0:ℝ) δ, ∀ q : Plane,
      x-q = dist x q • t → u (x+d • t) ≠ u q → ∀ t₀ : Plane, ∀ ψ lam : ℝ,
        0 < lam → ψ = -fderiv ℝ f s t₀ → lam*‖fderiv ℝ f s‖ ≤ ψ →
        supportH u (f x) (x+d • t) q x + ((1-dist t t₀/lam)*ψ-η)*d^2/2 ≤
          slack u (f x) (x+d • t) q := by
  intro f
  obtain ⟨δ,hd,h⟩ := uniformLevelGrowth k (fun s m => levelSmooth hs (gap s m)) he
  refine ⟨δ,hd,?_⟩
  intro s m x hx t ht d md q ray neq t₀ ψ lam hl eq l
  apply inwardGrowth (hs.of_le (by simp)) md.1 ht ray neq
  intro r mr
  have g := h s m x hx t ht r ⟨mr.1,mr.2.trans md.2⟩ t₀
  refine le_trans (mul_le_mul_of_nonneg_right ?_ mr.1.le) g
  have j := mul_le_mul_of_nonneg_left l (dist_nonneg (x := t) (y := t₀))
  have a : ‖fderiv ℝ f s‖*dist t t₀ ≤ dist t t₀/lam*ψ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith
  rw [sub_mul,one_mul]
  change ψ = -fderiv ℝ (fun x => X (jacobian u x)) s t₀ at eq
  unfold f at a
  linarith
#print axioms uniformLevelGrowth
#print axioms inwardEstimate
