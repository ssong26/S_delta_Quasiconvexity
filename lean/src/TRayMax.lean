import TFinal
open Set MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
def rayDir (p q : Plane) := (dist p q)⁻¹ • (p-q)
def supportH (u : Plane → Plane) (c : ℝ) (p q x : Plane) :=
  c*dist x q - ⟪rayDir (u p) (u q),u x-u q⟫
theorem rayScale (p q : Plane) : dist p q • rayDir p q = p-q := by
  by_cases h : p = q
  · simp [h]
  exact smul_inv_smul₀ (dist_pos.mpr h).ne' _
theorem rayUnit {p q : Plane} (h : p ≠ q) : ‖rayDir p q‖ = 1 := by
  rw [rayDir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (dist_pos.mpr h)),
    ← dist_eq_norm,inv_mul_cancel₀ (dist_pos.mpr h).ne']
theorem sameImageRay {u : Plane → Plane} {K : Set Plane} {p q r : Plane} {c : ℝ}
    (hc : 0 < c) (hk : allowed u c K) (mq : q ∈ K) (mr : r ∈ K)
    (nq : p ≠ q) (nr : p ≠ r) (sq : slack u c p q = 0) (sr : slack u c p r = 0)
    (e : rayDir p q = rayDir p r) :
    rayDir (u p) (u q) = rayDir (u p) (u r) := by
  have a := (sub_eq_zero.mp sq).symm
  have b := (sub_eq_zero.mp sr).symm
  have l := hk.2.2.dist_le_mul q mq r mr
  rw [Real.coe_toNNReal _ hc.le] at l
  have w (x y z : Plane) : dist y z = ‖dist x y • rayDir x y - dist x z • rayDir x z‖ := by
    rw [rayScale,rayScale,sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm]
  have h := pow_le_pow_left₀ dist_nonneg l 2
  rw [w (u p),w p q r,a,b,e,← sub_smul,norm_smul,rayUnit nr,mul_one,Real.norm_eq_abs,
    mul_pow,sq_abs,norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,
    real_inner_smul_right,rayUnit (dist_pos.mp (a.symm ▸ mul_pos hc (dist_pos.mpr nq))),
    rayUnit (dist_pos.mp (b.symm ▸ mul_pos hc (dist_pos.mpr nr))),
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (mul_pos hc (dist_pos.mpr nq)),
    abs_of_pos (mul_pos hc (dist_pos.mpr nr))] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have d := mul_pos (mul_pos hc hc) (mul_pos (dist_pos.mpr nq) (dist_pos.mpr nr))
  by_contra ne
  have t := mul_pos d (sq_pos_of_ne_zero ne)
  rw [norm_sub_sq_real,rayUnit (dist_pos.mp (a.symm ▸ mul_pos hc (dist_pos.mpr nq))),
    rayUnit (dist_pos.mp (b.symm ▸ mul_pos hc (dist_pos.mpr nr)))] at t
  nlinarith only [t,h]
theorem distDerivative {p q : Plane} (h : p ≠ q) :
    fderiv ℝ (fun x => dist x q) p = innerSL ℝ (rayDir p q) := by
  let l := innerSL ℝ (rayDir p q)
  have d : DifferentiableAt ℝ (fun x => dist x q) p :=
    differentiableAt_id.dist ℝ (differentiableAt_const q) h
  have b := l.hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const q)
  have m : IsLocalMin (fun x => dist x q - l (x-q)) p := by
    apply IsMinOn.isLocalMin (s := univ) _ Filter.univ_mem
    intro x _
    change dist p q - ⟪rayDir p q,p-q⟫ ≤ dist x q - ⟪rayDir p q,x-q⟫
    have z : ⟪rayDir p q,p-q⟫ = dist p q := by
      unfold rayDir
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,← dist_eq_norm,sq,
        ← mul_assoc,inv_mul_cancel₀ (dist_pos.mpr h).ne',one_mul]
    rw [z,sub_self,sub_nonneg,dist_eq_norm]
    exact (real_inner_le_norm _ _).trans (by rw [rayUnit h,one_mul])
  have a := (d.hasFDerivAt.sub b).unique
    (show HasFDerivAt (fun x => dist x q - l (x-q)) 0 p by
      rw [← m.fderiv_eq_zero]; exact (d.sub b.differentiableAt).hasFDerivAt)
  exact sub_eq_zero.mp a

theorem sameSupportGradient {u : Plane → Plane} {K : Set Plane} {p q r : Plane} {c : ℝ}
    (hu : ContDiff ℝ 1 u) (hc : 0 < c) (hk : allowed u c K) (mq : q ∈ K) (mr : r ∈ K)
    (nq : p ≠ q) (nr : p ≠ r) (sq : slack u c p q = 0) (sr : slack u c p r = 0)
    (e : rayDir p q = rayDir p r) :
    fderiv ℝ (supportH u c p q) p = fderiv ℝ (supportH u c p r) p := by
  have form (y : Plane) (n : p ≠ y) :
      fderiv ℝ (supportH u c p y) p =
        c • innerSL ℝ (rayDir p y) -
        (innerSL ℝ (rayDir (u p) (u y))).comp (fderiv ℝ u p) := by
    have d : DifferentiableAt ℝ (fun x => dist x y) p :=
      differentiableAt_id.dist ℝ (differentiableAt_const y) n
    have a := d.hasFDerivAt
    rw [distDerivative n] at a
    exact ((a.const_mul c).sub ((innerSL ℝ (rayDir (u p) (u y))).hasFDerivAt.comp p
      (((hu.differentiable one_ne_zero) p).hasFDerivAt.sub_const (u y)))).fderiv
  rw [form q nq,form r nr,e,sameImageRay hc hk mq mr nq nr sq sr e]
theorem farthestRay {u : Plane → Plane} {A : Mat} {K : Set Plane} {p q : Plane} {c : ℝ}
    (hu : Continuous u) (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c)
    (hk : allowed u c K) (mq : q ∈ K) (nq : p ≠ q) (sq : slack u c p q = 0) :
    ∃ r ∈ K, p ≠ r ∧ slack u c p r = 0 ∧ rayDir p r = rayDir p q ∧
      ∀ y ∈ K, slack u c p y = 0 → rayDir p y = rayDir p q → dist p y ≤ dist p r := by
  obtain ⟨D,hD,b⟩ := farMargin hu ha hp hc
  have bd (y : Plane) (s : slack u c p y = 0) : y ∈ closedBall p D := by
    rw [mem_closedBall,dist_comm]
    by_contra! l
    unfold slack at s
    nlinarith [b p y l.le]
  let S := closedBall p D ∩ K ∩ {y | slack u c p y = 0} ∩
    {y | p-y = dist p y • rayDir p q}
  have comp : IsCompact S :=
    (((isCompact_closedBall p D).inter_right hk.1).inter_right
      (isClosed_eq (by unfold slack;fun_prop) continuous_const)).inter_right
        (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨r,⟨⟨⟨_,mr⟩,sr⟩,e⟩,maxr⟩ := comp.exists_isMaxOn
    (show S.Nonempty from ⟨q,⟨⟨bd q sq,mq⟩,sq⟩,(rayScale p q).symm⟩)
    (continuous_const.dist continuous_id).continuousOn
  have m (y : Plane) (hy : y ∈ K) (s : slack u c p y = 0) (a : rayDir p y = rayDir p q) :
      dist p y ≤ dist p r := maxr ⟨⟨⟨bd y s,hy⟩,s⟩,by change p-y = _;rw [← a,rayScale]⟩
  have pos := (dist_pos.mpr nq).trans_le (m q mq sq rfl)
  refine ⟨r,mr,dist_pos.mp pos,sr,?_,m⟩
  change p-r = _ at e
  unfold rayDir at e ⊢; rw [e,inv_smul_smul₀ pos.ne']
theorem farRatio {u : Plane → Plane} {K : Set Plane} {p q r e : Plane} {c : ℝ}
    (hu : ContDiff ℝ 1 u) (hc : 0 < c) (hk : allowed u c K) (mq : q ∈ K) (mr : r ∈ K)
    (nq : p ≠ q) (nr : p ≠ r) (sq : slack u c p q = 0) (sr : slack u c p r = 0)
    (a : rayDir p q = rayDir p r) (l : dist p q ≤ dist p r)
    (pos : 0 < fderiv ℝ (supportH u c p r) p e) :
    dist p q / fderiv ℝ (supportH u c p q) p e ≤
    dist p r / fderiv ℝ (supportH u c p r) p e := by
  rw [sameSupportGradient hu hc hk mq mr nq nr sq sr a]
  exact div_le_div_of_nonneg_right l pos.le

def outerPair (u : Plane → Plane) (K : Set Plane) (c : ℝ) (p q : Plane) :=
  p ∈ K ∧ q ∈ K ∧ p ≠ q ∧ slack u c p q = 0 ∧
    ∀ y ∈ K, slack u c p y = 0 → rayDir p y = rayDir p q → dist p y ≤ dist p q

theorem outerUnique {u : Plane → Plane} {K : Set Plane} {c : ℝ} {p q r : Plane}
    (a : outerPair u K c p q) (b : outerPair u K c p r) (e : rayDir p q = rayDir p r) :
    q = r := by
  have l := le_antisymm (b.2.2.2.2 q a.2.1 a.2.2.2.1 e) (a.2.2.2.2 r b.2.1 b.2.2.2.1 e.symm)
  have h := rayScale p q
  rw [l,e,rayScale] at h
  exact sub_right_inj.mp h.symm


theorem shiftOuter {u : Plane → Plane} {K : Set Plane} {A : Mat} {c : ℝ} {p q : Plane}
    (hp : AffPer A u) (hk : PerSet K) (h : outerPair u K c p q) (n : Z) :
    outerPair u K c (p+shift n) (q+shift n) := by
  unfold AffPer at hp
  refine ⟨hk p h.1 n,hk q h.2.1 n,fun e => h.2.2.1 (add_right_cancel e),?_,?_⟩
  · simpa only [slack,hp,dist_add_right] using h.2.2.2.1
  intro y hy
  obtain ⟨z,hz,rfl⟩ : ∃ z ∈ K, y = z+shift n :=
    ⟨y+shift (-n),hk y hy (-n),by rw [show shift (-n) = -shift n by ext i;simp [shift]];abel⟩
  simpa only [slack,hp,dist_add_right,rayDir,add_sub_add_right_eq_sub] using h.2.2.2.2 z hz

theorem outerMark {u : Plane → Plane} {K : Set Plane} {A : Mat} {c : ℝ} {p q x y : Plane}
    (hp : AffPer A u) (hk : PerSet K) (a : outerPair u K c p q) (b : outerPair u K c x y)
    (e : direction (mark p q) = direction (mark x y)) : mark p q = mark x y := by
  have l : proj p = proj x := congrArg Prod.fst e
  obtain ⟨n,h⟩ := (show p-x ∈ range shift from QuotientAddGroup.eq_iff_sub_mem.mp l)
  have k : p = x+shift n := by rw [h];abel
  subst p
  refine (markSame _ _ _ _).mpr ⟨n,rfl,outerUnique a (shiftOuter hp hk b n) ?_⟩
  simp only [rayDir,add_sub_add_right_eq_sub,dist_eq_norm]
  exact congrArg Prod.snd e

theorem outerCount {u : Plane → Plane} {K : Set Plane} {A : Mat} {c : ℝ}
    {M : EndIndex → Mark} {E : Set EndIndex}
    (hp : AffPer A u) (hk : PerSet K) (h : InjOn M E)
    (valid : ∀ z ∈ E, ∃ p q, M z = mark p q ∧ outerPair u K c p q) :
    InjOn (direction ∘ M) E := by
  intro x hx y hy e
  obtain ⟨p,q,a,b⟩ := valid x hx
  obtain ⟨r,s,d,f⟩ := valid y hy
  apply h hx hy
  simp only [Function.comp_apply,a,d] at e ⊢
  exact outerMark hp hk b f e
#print axioms rayScale
#print axioms rayUnit
#print axioms sameImageRay
#print axioms distDerivative
#print axioms sameSupportGradient
#print axioms farthestRay
#print axioms farRatio
#print axioms outerUnique
#print axioms shiftOuter
#print axioms outerMark
#print axioms outerCount

