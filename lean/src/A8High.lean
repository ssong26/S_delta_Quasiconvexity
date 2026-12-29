import A8Length
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem highExit8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {a B γ : ℝ} (ha : 1 < a) (hab : a ≤ B) (hg : 0 < γ) :
    ∃ r > (0:ℝ), ∀ c ∈ Icc a B, ∀ K, allowed u c K →
    ∀ ε β : ℝ, 0 < ε → ε < c → ε < γ/2 →
    ∀ z ∈ pairs8 u c ε β K, X (jacobian u z.1) ≤ c → γ ≤ tilt u c z.1 z.2 →
    ∀ R > (0:ℝ), dist z.1 z.2 ≤ R → ∀ e : Plane, ‖e‖ = 1 →
    dist (-rayDir z.1 z.2) e ≤ γ/(4*B) →
    ∀ t ∈ Icc (4*R/γ*ε) r, z.1+t • e ∉ K := by
  obtain ⟨δ,hd,M,hM,y⟩ := quadraticError (f := u) compactCell
    (fun _ _ => (hs.of_le (by simp) : ContDiff ℝ 2 u).contDiffAt)
  let l := min δ (γ/(2*M))
  have hl : 0 < l := by unfold l;positivity
  have bp : 0 < B := by linarith
  let H := M+B/(2*l)
  have hH : 0 < H := by unfold H;positivity
  refine ⟨min (δ/2) (γ/(4*H)),by positivity,?_⟩
  rintro c hc K hk ε β he ec eg ⟨p,q⟩ m reg g R hR bound e ne close t ht claim
  obtain ⟨n,v⟩ := pair8Nonzero ec m
  have bad : slack u c p q < ε*dist p q := m.2.2
  have pc : 0 < c := he.trans ec
  have d : l ≤ dist p q := by
    by_contra! j
    obtain ⟨d₁,d₂⟩ := lt_min_iff.mp j
    have z := tiltLength n v (y p m.1.2 q (by rwa [dist_comm])) bad
    change γ ≤ tilt u c p q at g
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*M)).mp d₂]
  let L := linearSupport u c p q p
  have i : L (rayDir p q) = tilt u c p q := by
    change c*⟪rayDir p q,rayDir p q⟫ - _ = _
    rw [real_inner_self_eq_norm_sq,rayUnit n,one_pow,mul_one];rfl
  have v₁ : L e ≤ -(γ/2) := by
    have z := L.le_opNorm (-rayDir p q-e)
    rw [map_sub,map_neg,i,Real.norm_eq_abs,← dist_eq_norm] at z
    have h : ‖L‖ ≤ 2*B := (linearSupportNorm pc n v reg).trans (by linarith [hc.2])
    have w := z.trans (mul_le_mul h close dist_nonneg (by positivity))
    rw [show 2*B*(γ/(4*B)) = γ/2 by field_simp;ring] at w
    change γ ≤ tilt u c p q at g
    linarith [(abs_le.mp w).1]
  have tp : 0 < t := lt_of_lt_of_le (by positivity : 0 < 4*R/γ*ε) ht.1
  have et : dist (p+t • e) p = t := by
    rw [dist_self_add_left,norm_smul,ne,mul_one,Real.norm_eq_abs,abs_of_pos tp]
  obtain ⟨w₁,w₂⟩ := le_min_iff.mp ht.2
  have s := supportQuad pc n v (y p m.1.2 (p+t • e) (by linarith))
  rw [supportAt c v,add_sub_cancel_left,map_smul,smul_eq_mul,et] at s
  have w₃ : M+c/(2*dist p q) ≤ H := by unfold H;gcongr;exact hc.2
  have w₄ : 0 ≤ supportH u c p q (p+t • e) :=
    (show 0 ≤ slack u c (p+t • e) q from sub_nonneg.mpr (by
      simpa only [Real.coe_toNNReal _ pc.le] using hk.2.2.dist_le_mul _ claim q m.2.1)).trans
      (supportUpper _ _ _ _ _)
  have w₅ := ht.1
  rw [div_mul_eq_mul_div] at w₅
  change dist p q ≤ R at bound
  unfold L at v₁
  linarith only [s,w₄,bad,(div_le_iff₀ hg).mp w₅,mul_le_mul_of_nonneg_left bound he.le,
    mul_le_mul_of_nonneg_left v₁ tp.le,mul_le_mul_of_nonneg_right w₃ (sq_nonneg t),
    mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 4*H)).mp w₂) tp.le]
#print axioms highExit8
