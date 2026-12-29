import E2Cover
import KLevel
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

theorem areaBound (a b : Plane) : |areaSign 0 a b| ≤ ‖a‖*‖b‖ := by
  by_cases h : a = 0
  · subst h;simp [areaSign]
  have p : 0 < ‖a‖ := norm_pos_iff.mpr h
  have f := frameDot (a := ‖a‖⁻¹ • a) (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ p.ne']) b b
  rw [real_inner_self_eq_norm_sq] at f
  have e : areaSign 0 (‖a‖⁻¹ • a) b = ‖a‖⁻¹*areaSign 0 a b := by simp [areaSign];ring
  rw [e] at f
  have g : |‖a‖⁻¹*areaSign 0 a b| ≤ ‖b‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs]
    nlinarith [sq_nonneg ⟪‖a‖⁻¹ • a,b⟫]
  rw [abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p] at g
  exact g

theorem areaSubL (a b c : Plane) : areaSign 0 (a-b) c = areaSign 0 a c - areaSign 0 b c := by
  simp [areaSign];ring
theorem areaSubR (a b c : Plane) : areaSign 0 c (a-b) = areaSign 0 c a - areaSign 0 c b := by
  simp [areaSign];ring
theorem areaSmulR (r : ℝ) (a b : Plane) : areaSign 0 a (r • b) = r*areaSign 0 a b := by
  simp [areaSign];ring
theorem areaSmulL (r : ℝ) (a b : Plane) : areaSign 0 (r • a) b = r*areaSign 0 a b := by
  simp [areaSign];ring
theorem areaAnti (a b : Plane) : areaSign 0 a b = -areaSign 0 b a := by
  simp [areaSign];ring

theorem normalUnit {f : Plane → ℝ} {s : Plane} (n : 0 < ‖fderiv ℝ f s‖) :
    ‖levelNormal f s‖ = 1 := by
  have h : 0 < ‖grad f s‖ := by
    unfold grad;rwa [LinearIsometryEquiv.norm_map]
  unfold levelNormal
  rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ h.ne']

theorem normalInner {f : Plane → ℝ} (s v : Plane) :
    ⟪levelNormal f s,v⟫ = ‖fderiv ℝ f s‖⁻¹*fderiv ℝ f s v := by
  unfold levelNormal
  rw [real_inner_smul_left]
  congr 1
  · unfold grad;rw [LinearIsometryEquiv.norm_map]
  · unfold grad;exact InnerProductSpace.toDual_symm_apply

theorem normalCont {f : Plane → ℝ} {s : Plane} (hs : ContDiffAt ℝ 2 f s)
    (n : 0 < ‖fderiv ℝ f s‖) : ContinuousAt (levelNormal f) s := by
  have d : ContinuousAt (fderiv ℝ f) s := hs.continuousAt_fderiv (by simp)
  have g : ContinuousAt (grad f) s := (LinearIsometryEquiv.continuous _).continuousAt.comp d
  have h : ‖grad f s‖ ≠ 0 := by unfold grad;rw [LinearIsometryEquiv.norm_map];exact n.ne'
  unfold levelNormal
  exact (g.norm.inv₀ h).smul g

structure ArcChart (f : Plane → ℝ) (p : Plane) where
  i : Fin 2
  σ : ℝ → Plane
  r : ℝ
  o : ℝ
  M : NNReal
  hr : 0 < r
  smooth : ∀ w ∈ ball (p i) r, ContDiffAt ℝ 2 σ w ∧ σ w i = w ∧ f (σ w) = f p
  back : ∀ x, dist x p < r → f x = f p → σ (x i) = x
  lip : LipschitzOnWith M σ (ball (p i) r)
  orient : ∀ w ∈ ball (p i) r, ∀ y ∈ ball (p i) r, w ≠ y →
    0 < o*(y-w)*areaSign 0 (levelNormal f (σ w)) (σ y-σ w)

theorem coordDist (x y : Plane) (i : Fin 2) : dist (x i) (y i) ≤ dist x y := by
  rw [Real.dist_eq,dist_eq_norm]
  exact PiLp.norm_apply_le (x-y) i

theorem coordDeriv {σ : ℝ → Plane} {T : Plane} {t : ℝ} (i : Fin 2) (h : HasDerivAt σ T t) :
    HasDerivAt (fun w => σ w i) (T i) t :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem arcChart {f : Plane → ℝ} {p : Plane} (s : ContDiffAt ℝ 2 f p)
    (n : 0 < ‖fderiv ℝ f p‖) : Nonempty (ArcChart f p) := by
  obtain ⟨i,σ,U,I,oU,pU,oI,h,b⟩ := slopeGraph8 s n
  obtain ⟨pI,e⟩ := b p pU rfl
  obtain ⟨cσ,ci,cf,_⟩ := h _ pI
  let t := p i
  let T := deriv σ t
  have st : HasStrictDerivAt σ T t := cσ.hasStrictDerivAt (cσ.differentiableAt (by simp)).hasDerivAt (by simp)
  have hT : T i = 1 := by
    have a : HasDerivAt (fun w => σ w i) (T i) t := by
      exact coordDeriv i st.hasDerivAt
    have b' : HasDerivAt (fun w => σ w i) 1 t := by
      refine (hasDerivAt_id' t).congr_of_eventuallyEq ?_
      filter_upwards [oI.mem_nhds pI] with w m using (h w m).2.1
    exact a.unique b'
  have T1 : 1 ≤ ‖T‖ := by
    have := PiLp.norm_apply_le T i
    rwa [hT,norm_one] at this
  let N := levelNormal f p
  have uN : ‖N‖ = 1 := normalUnit n
  have tan : ⟪N,T⟫ = 0 := by
    unfold N
    rw [normalInner]
    have a : HasDerivAt (fun w => f (σ w)) (fderiv ℝ f p T) t := by
      have d := (s.differentiableAt (by simp)).hasFDerivAt
      rw [← e] at d
      have := d.comp_hasDerivAt t st.hasDerivAt
      rwa [e] at this
    have b' : HasDerivAt (fun w => f (σ w)) 0 t := by
      refine (hasDerivAt_const t (f p)).congr_of_eventuallyEq ?_
      filter_upwards [oI.mem_nhds pI] with w m using (h w m).2.2.1
    rw [a.unique b',mul_zero]
  let A := areaSign 0 N T
  have hA : |A| = ‖T‖ := by
    have := frameDot uN T T
    rw [tan,real_inner_self_eq_norm_sq] at this
    rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs]
    unfold A;nlinarith
  have Apos : 0 < |A| := by rw [hA];linarith
  -- strict derivative
  have sd := st.isLittleO.def (show (0:ℝ) < 1/4 by norm_num)
  rw [nhds_prod_eq] at sd
  obtain ⟨V,mV,hV⟩ := Filter.mem_prod_same_iff.mp sd
  have cN : ∀ᶠ w in 𝓝 t, dist (levelNormal f (σ w)) N < 1/4 := by
    have q : ContinuousAt (fun w => levelNormal f (σ w)) t :=
      ContinuousAt.comp (g := levelNormal f) (f := σ) (by rw [show σ t = p from e];exact normalCont s n) cσ.continuousAt
    have := (Metric.continuousAt_iff'.mp q) (1/4) (by norm_num)
    rwa [show σ t = p from e] at this
  obtain ⟨r1,h1,b1⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem mV cN) (oI.mem_nhds pI))
  obtain ⟨r2,h2,b2⟩ := Metric.mem_nhds_iff.mp (oU.mem_nhds pU)
  have strict (w) (hw : w ∈ ball t (min r1 r2)) (y) (hy : y ∈ ball t (min r1 r2)) :
      ‖σ y-σ w-(y-w) • T‖ ≤ 1/4 * |y-w| := by
    have a := b1 (ball_subset_ball (min_le_left _ _) hw)
    have b := b1 (ball_subset_ball (min_le_left _ _) hy)
    have := hV (mk_mem_prod b.1.1 a.1.1)
    simpa using this
  refine ⟨⟨i,σ,min r1 r2,SignType.sign A,(‖T‖+1/4).toNNReal,lt_min h1 h2,?_,?_,?_,?_⟩⟩
  · intro w m
    have a := h w (b1 (ball_subset_ball (min_le_left _ _) m)).2
    exact ⟨a.1,a.2.1,a.2.2.1⟩
  · intro x d l
    exact (b x (b2 (mem_ball.mpr (d.trans_le (min_le_right _ _)))) l).2
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy w hw
    rw [Real.coe_toNNReal _ (by positivity),dist_eq_norm,Real.dist_eq]
    have a := strict w hw y hy
    have b' := norm_add_le (σ y-σ w-(y-w) • T) ((y-w) • T)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs] at b'
    linarith
  · intro w hw y hy ne
    have a := strict w hw y hy
    have q : 0 < |y-w| := abs_pos.mpr (sub_ne_zero.mpr ne.symm)
    have dn : ‖levelNormal f (σ w)-N‖ < 1/4 := by
      rw [← dist_eq_norm];exact (b1 (ball_subset_ball (min_le_left _ _) hw)).1.2
    have l : ‖σ y-σ w‖ ≤ (‖T‖+1/4) * |y-w| := by
      have b' := norm_add_le (σ y-σ w-(y-w) • T) ((y-w) • T)
      rw [sub_add_cancel,norm_smul,Real.norm_eq_abs] at b'
      linarith
    have x1 := areaBound (levelNormal f (σ w)-N) (σ y-σ w)
    have x2 := areaBound N (σ y-σ w-(y-w) • T)
    rw [areaSubL] at x1
    rw [areaSubR,areaSmulR,uN,one_mul] at x2
    have x3 := x1.trans (mul_le_mul dn.le l (norm_nonneg _) (by norm_num))
    set Q := areaSign 0 (levelNormal f (σ w)) (σ y-σ w)
    have key : |Q-(y-w)*A| < |A| * |y-w| := by
      have tr := abs_add_le (Q-areaSign 0 N (σ y-σ w)) (areaSign 0 N (σ y-σ w)-(y-w)*A)
      rw [sub_add_sub_cancel] at tr
      have x4 := x2.trans a
      rw [hA]
      nlinarith
    rw [← abs_mul] at key
    have sgn : (SignType.sign A:ℝ)*A = |A| := sign_mul_self A
    have : (SignType.sign A:ℝ)*(y-w)*Q = (SignType.sign A:ℝ)*(y-w)*(Q-(y-w)*A)+(y-w)^2 * |A| := by
      rw [← sgn];ring
    rw [this]
    have s1 : |(SignType.sign A:ℝ)| ≤ 1 := by
      rcases lt_trichotomy A 0 with h|h|h <;> simp [h]
    have z : |(SignType.sign A:ℝ)*(y-w)*(Q-(y-w)*A)| < (y-w)^2 * |A| := by
      rw [abs_mul,abs_mul]
      calc _ ≤ 1 * |y-w| * |Q-(y-w)*A| := by gcongr
        _ < |y-w| * |A*(y-w)| := by rw [one_mul];exact mul_lt_mul_of_pos_left key q
        _ = _ := by rw [abs_mul,← sq_abs (y-w)];ring
    linarith [(abs_lt.mp z).1]
#print axioms arcChart
