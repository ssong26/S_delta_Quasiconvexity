import Diff
import A
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
def e0 := pair 1 0
def e1 := pair 0 1
theorem dot (p q : Plane) : ⟪p,q⟫ = p 0*q 0 + p 1*q 1 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
theorem nsq (p : Plane) : ‖p‖^2 = (p 0)^2 + (p 1)^2 := by
  rw [← real_inner_self_eq_norm_sq,dot]; ring
theorem ev (f : Plane → ℝ) (x a : Plane) : ⟪grad f x,a⟫ = der f a x := by
  change (InnerProductSpace.toDual ℝ Plane (grad f x)) a = _
  rw [grad,LinearIsometryEquiv.apply_symm_apply];rfl
theorem coords (f : Plane → ℝ) (x : Plane) :
    grad f x 0 = der f e0 x ∧ grad f x 1 = der f e1 x := by
  rw [← ev,← ev,dot,dot]
  simp [e0,e1,pair]
variable {f g : Plane → ℝ} {K M : NNReal}
theorem affineLip (p : Plane) (hf : LipschitzWith K f) :
    LipschitzWith (‖p‖₊ + K) (W p f) := by
  have hp : LipschitzWith ‖p‖₊ (fun x : Plane => ⟪p,x⟫) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← inner_sub_right,dist_eq_norm]
    exact norm_inner_le_norm _ _
  exact hp.add hf
theorem affineDer (p a : Plane) (hf : LipschitzWith K f) :
    der (W p f) a =ᵐ[μ] fun x => ⟪p,a⟫ + der f a x := by
  filter_upwards [ae_restrict_of_ae (rademacher f hf)] with x h
  have e := ((InnerProductSpace.toDual ℝ Plane p).hasFDerivAt (x := x)).add h.hasFDerivAt
  unfold der
  change fderiv ℝ ((InnerProductSpace.toDual ℝ Plane p : Plane → ℝ) + f) x a = _
  rw [e.fderiv];rfl
theorem linearMean (p a : Plane) (hf : LipschitzWith K f) (hp : Per f) :
    (∫ x, der (W p f) a x ∂μ) = ⟪p,a⟫ := by
  rw [integral_congr_ae (affineDer p a hf),integral_add (integrable_const _) (di hf a),
    mass,meanZero hf hp,add_zero]
theorem plusI (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ := hf.add hg
#print axioms plusI
theorem affineProd (p q a b : Plane) (hf : LipschitzWith K f) (hg : LipschitzWith M g)
    (hp : Per f) (hq : Per g) :
    (∫ x, der (W p f) a x * der (W q g) b x ∂μ) =
      ⟪p,a⟫ * ⟪q,b⟫ + ∫ x, der f a x * der g b x ∂μ := by
  have e : (fun x => der (W p f) a x * der (W q g) b x) =ᵐ[μ]
      fun x => ⟪p,a⟫ * ⟪q,b⟫ + ⟪p,a⟫ * der g b x + ⟪q,b⟫ * der f a x + der f a x * der g b x := by
    filter_upwards [affineDer p a hf,affineDer q b hg] with x u v
    rw [u,v];ring
  rw [integral_congr_ae e,integral_add (plusI (plusI (integrable_const _)
    ((di hg b).const_mul _)) ((di hf a).const_mul _)) (dpi hf hg a b),
    integral_add (plusI (integrable_const _) ((di hg b).const_mul _)) ((di hf a).const_mul _),
    integral_add (integrable_const _) ((di hg b).const_mul _),mass,integral_const_mul,integral_const_mul,
    meanZero hf hp,meanZero hg hq];ring

def gain (f g : Plane → ℝ) (x : Plane) := ⟪grad f x,grad g x - grad f x⟫
def gainDir (f g : Plane → ℝ) (a x : Plane) :=
  der f a x * der g a x - der f a x * der f a x
theorem gainEq (f g : Plane → ℝ) :
    gain f g = fun x => gainDir f g e0 x + gainDir f g e1 x := by
  ext x
  simp only [gain,gainDir,inner_sub_right,dot,(coords f x).1,(coords f x).2,
    (coords g x).1,(coords g x).2];ring
theorem gdInt (hf : LipschitzWith K f) (hg : LipschitzWith M g) (a : Plane) :
    Integrable (gainDir f g a) μ := (dpi hf hg a a).sub (dpi hf hf a a)
theorem gainInt (hf : LipschitzWith K f) (hg : LipschitzWith M g) :
    Integrable (gain f g) μ := by rw [gainEq];exact (gdInt hf hg _).add (gdInt hf hg _)
theorem A2ii {p : Plane} (he : LipschitzWith K f) (hp : Per f) (hf : Good p g)
    (hv : ∀ ξ, Good p ξ → (∫ y, (f y - g y) * (ξ y - g y) ∂μ) ≤ 0) :
    0 ≤ ∫ x, gain (W p g) (W p f) x ∂μ := by
  have hl := goodLip hf
  have hu := affineLip p he
  have hw := hf.2.2
  have h (a : Plane) : 0 ≤ ∫ x, gainDir (W p g) (W p f) a x ∂μ := by
    unfold gainDir
    rw [integral_sub (dpi hw hu a a) (dpi hw hw a a),affineProd p p a a hl he hf.2.1 hp,
      affineProd p p a a hl hl hf.2.1 hf.2.1,add_sub_add_left_eq_sub,← integral_sub
        (dpi hl he a a) (dpi hl hl a a)]
    have en := energy (he.sub hl) hl (fun x n => by dsimp;rw [hp,hf.2.1]) hf.2.1
      (fun b => hv _ (good_shift hf b)) a
    refine en.trans_eq (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (rademacher f he),ae_restrict_of_ae (rademacher g hl)] with x u v
    unfold der
    rw [fderiv_fun_sub u v,sub_apply];ring
  rw [gainEq,integral_add (gdInt hw hu _) (gdInt hw hu _)]
  exact add_nonneg (h _) (h _)
theorem A2 (p : Plane) (hp : ‖p‖ ≤ 1) (η : Plane → ℝ) {K : NNReal}
    (he : LipschitzWith K η) (hper : Per η) :
    ∃ ζ : Plane → ℝ, Per ζ ∧ LipschitzWith (1+‖p‖₊) ζ ∧ LipschitzWith 1 (W p ζ) ∧
      (∀ᵐ x ∂volume, (grad (W p ζ) x = grad (W p η) x ∧ ‖grad (W p ζ) x‖ ≤ 1) ∨
        ‖grad (W p ζ) x‖ = 1) ∧
      0 ≤ ∫ x, ⟪grad (W p ζ) x,grad (W p η) x - grad (W p ζ) x⟫ ∂μ := by
  obtain ⟨ζ,hζ,hv⟩ := projectGood hp he.continuous
  exact ⟨ζ,hζ.2.1,goodLip hζ,hζ.2.2,A2i he hper hζ hv,A2ii he hper hζ hv⟩
#print axioms dot
#print axioms nsq
#print axioms ev
#print axioms coords
#print axioms affineLip
#print axioms affineDer
#print axioms linearMean
#print axioms affineProd
#print axioms gainEq
#print axioms gdInt
#print axioms gainInt
#print axioms A2ii
#print axioms A2

