import GJoint
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
attribute [local irreducible] pert emb wave

/-- pairing used for the gradient of a wave -/
def wd (v h : Plane) : ℝ := 2*Real.pi*(v 0*h 0+v 1*h 1)
theorem wdGrad (p v h : Plane) : fderiv ℝ (wave p v) p h = wd v h := waveGrad p v h

/-- derivative of a product whose scalar factor vanishes -/
theorem vanishProd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Plane → ℝ} {K : Plane → F} {p : Plane}
    (ha : DifferentiableAt ℝ a p) (hK : DifferentiableAt ℝ K p) (z : a p = 0) :
    fderiv ℝ (fun x => a x • K x) p = (fderiv ℝ a p).smulRight (K p) := by
  have := (ha.hasFDerivAt.smul hK.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => a x • K x) p = _ at this
  rw [this,z,zero_smul,zero_add]

theorem jetTwo (p v v' t : Plane) : ∃ w : Par, fderiv ℝ (pert w) p = 0 ∧
    ∀ h k, fderiv ℝ (fderiv ℝ (pert w)) p h k = (wd v h*wd v' k+wd v' h*wd v k) • t := by
  obtain ⟨w,hw⟩ := pertTwo p v v' t
  refine ⟨w,?_⟩
  let a := wave p v
  let b := wave p v'
  have sa : ContDiff ℝ ∞ a := waveSmooth p v
  have sb : ContDiff ℝ ∞ b := waveSmooth p v'
  let Ak := fun x => (fderiv ℝ a x).smulRight t
  let Bk := fun x => (fderiv ℝ b x).smulRight t
  have sA : ContDiff ℝ ∞ Ak := (sa.fderiv_right (by simp)).smulRight contDiff_const
  have sB : ContDiff ℝ ∞ Bk := (sb.fderiv_right (by simp)).smulRight contDiff_const
  have e : fderiv ℝ (pert w) = fun x => a x • Bk x+b x • Ak x := by
    funext x
    have da := ((sa.differentiable (by simp)) x).hasFDerivAt
    have db := ((sb.differentiable (by simp)) x).hasFDerivAt
    rw [show pert w = fun x => (a x*b x) • t from funext hw]
    have D : HasFDerivAt (fun x => (a x*b x) • t) ((a x • fderiv ℝ b x+b x • fderiv ℝ a x).smulRight t) x :=
      (da.mul db).smul_const t
    rw [D.fderiv]
    ext1 h
    change (a x*fderiv ℝ b x h+b x*fderiv ℝ a x h) • t = a x • (fderiv ℝ b x h • t)+b x • (fderiv ℝ a x h • t)
    rw [add_smul,mul_smul,mul_smul]
  have a0 : a p = 0 := waveZero p v
  have b0 : b p = 0 := waveZero p v'
  constructor
  · rw [e];ext1 h
    change a p • Bk p h+b p • Ak p h = 0
    rw [a0,b0,zero_smul,zero_smul,add_zero]
  · intro h k
    have da := (sa.differentiable (by simp)) p
    have db := (sb.differentiable (by simp)) p
    have dA := (sA.differentiable (by simp)) p
    have dB := (sB.differentiable (by simp)) p
    have D : fderiv ℝ (fun x => a x • Bk x+b x • Ak x) p =
        fderiv ℝ (fun x => a x • Bk x) p+fderiv ℝ (fun x => b x • Ak x) p :=
      ((da.smul dB).hasFDerivAt.add (db.smul dA).hasFDerivAt).fderiv
    rw [e,D,vanishProd da dB a0,vanishProd db dA b0]
    change fderiv ℝ a p h • (fderiv ℝ b p k • t)+fderiv ℝ b p h • (fderiv ℝ a p k • t) = _
    rw [show fderiv ℝ a p h = wd v h from wdGrad _ _ _,show fderiv ℝ a p k = wd v k from wdGrad _ _ _,
      show fderiv ℝ b p h = wd v' h from wdGrad _ _ _,show fderiv ℝ b p k = wd v' k from wdGrad _ _ _,
      smul_smul,smul_smul,← add_smul]

theorem jetThree (p v t : Plane) : ∃ w : Par, fderiv ℝ (pert w) p = 0 ∧ fderiv ℝ (fderiv ℝ (pert w)) p = 0 ∧
    ∀ h k l, fderiv ℝ (fderiv ℝ (fderiv ℝ (pert w))) p h k l = (6*wd v h*wd v k*wd v l) • t := by
  obtain ⟨w,hw⟩ := pertThree p v t
  refine ⟨w,?_⟩
  let a := wave p v
  have sa : ContDiff ℝ ∞ a := waveSmooth p v
  have sD : ContDiff ℝ ∞ (fderiv ℝ a) := sa.fderiv_right (by simp)
  let Kk := fun x => ((3:ℝ) • fderiv ℝ a x).smulRight t
  have s3 (r : ℝ) : ContDiff ℝ ∞ (fun x => r • fderiv ℝ a x) := sD.const_smul r
  have sK : ContDiff ℝ ∞ Kk := (s3 3).smulRight contDiff_const
  let Lk := fun x => a x • fderiv ℝ Kk x+((2:ℝ) • fderiv ℝ a x).smulRight (Kk x)
  have sL : ContDiff ℝ ∞ Lk := (sa.smul (sK.fderiv_right (by simp))).add ((s3 2).smulRight sK)
  have da (x) := (sa.differentiable (by simp)) x
  have dK (x) := (sK.differentiable (by simp)) x
  have e : fderiv ℝ (pert w) = fun x => (a x*a x) • Kk x := by
    funext x
    have d := (da x).hasFDerivAt
    rw [show pert w = fun x => (a x*a x*a x) • t from funext hw]
    have D : HasFDerivAt (fun x => (a x*a x*a x) • t) (((a x*a x) • fderiv ℝ a x+a x • (a x • fderiv ℝ a x+a x • fderiv ℝ a x)).smulRight t) x :=
      ((d.mul d).mul d).smul_const t
    rw [D.fderiv]
    ext1 h
    change ((a x*a x)*fderiv ℝ a x h+a x*(a x*fderiv ℝ a x h+a x*fderiv ℝ a x h)) • t =
      (a x*a x) • (((3:ℝ)*fderiv ℝ a x h) • t)
    rw [smul_smul];congr 1;ring
  have e2 : fderiv ℝ (fderiv ℝ (pert w)) = fun x => a x • Lk x := by
    funext x
    have d := (da x).hasFDerivAt
    rw [e]
    have D : HasFDerivAt (fun x => (a x*a x) • Kk x) ((a x*a x) • fderiv ℝ Kk x+
        (a x • fderiv ℝ a x+a x • fderiv ℝ a x).smulRight (Kk x)) x := (d.mul d).smul (dK x).hasFDerivAt
    rw [D.fderiv]
    ext1 h
    change (a x*a x) • fderiv ℝ Kk x h+(a x*fderiv ℝ a x h+a x*fderiv ℝ a x h) • Kk x =
      a x • (a x • fderiv ℝ Kk x h+((2:ℝ)*fderiv ℝ a x h) • Kk x)
    rw [smul_add,smul_smul,smul_smul];congr 2;ring
  have a0 : a p = 0 := waveZero p v
  refine ⟨?_,?_,fun h k l => ?_⟩
  · rw [e];ext1 h;change (a p*a p) • Kk p h = 0;rw [a0,zero_mul,zero_smul]
  · rw [e2];ext1 h;ext1 k;change a p • Lk p h k = 0;rw [a0,zero_smul]
  rw [e2,vanishProd (da p) ((sL.differentiable (by simp)) p) a0]
  change fderiv ℝ a p h • (a p • fderiv ℝ Kk p k l+((2:ℝ)*fderiv ℝ a p k) • (((3:ℝ)*fderiv ℝ a p l) • t)) = _
  rw [a0,zero_smul,zero_add]
  rw [show fderiv ℝ a p h = wd v h from wdGrad _ _ _,show fderiv ℝ a p k = wd v k from wdGrad _ _ _,
    show fderiv ℝ a p l = wd v l from wdGrad _ _ _,smul_smul,smul_smul]
  congr 1;ring
#print axioms jetTwo
#print axioms jetThree
