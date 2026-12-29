import GJets
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
attribute [local irreducible] pert emb wave
variable {u : Plane → Plane}

def okay (u : Plane → Plane) (z : Plane × Par) : Prop := |Y (jet 0 (grd u z))| < opX (grd u z)
def phi (u : Plane → Plane) (z : Plane × Par) : ℝ := opX (grd u z)

theorem phiSmooth (hs : ContDiff ℝ ∞ u) {z : Plane × Par} (h : okay u z) : ContDiffAt ℝ ∞ (phi u) z :=
  (opXSmooth h).comp z (grdSmooth hs).contDiffAt
theorem phiEq (w : Par) : F[bend' u w] = fun x => phi u (x,w) := by
  funext x;change X (jacobian (bend' u w) x) = X (jet 0 (grd u (x,w)));rw [jacJet];rfl
theorem okayEq {w : Par} {p : Plane} : okay u (p,w) ↔ |Y (jacobian (bend' u w) p)| < X (jacobian (bend' u w) p) := by
  unfold okay opX;rw [jacJet];rfl
theorem okayOpen (hs : ContDiff ℝ ∞ u) {z : Plane × Par} (h : okay u z) : ∀ᶠ y in 𝓝 z, okay u y := by
  have g := (grdSmooth hs).continuous
  have a : Continuous (fun z => |Y (jet 0 (grd u z))|) := (Yc.comp ((jetC 0).comp g)).abs
  have b : Continuous (fun z => opX (grd u z)) := Xc.comp ((jetC 0).comp g)
  exact (isOpen_lt a b).mem_nhds h

theorem phiPart (hs : ContDiff ℝ ∞ u) {p : Plane} {w : Par} (h : okay u (p,w)) (k : Plane) :
    fderiv ℝ F[bend' u w] p k = fderiv ℝ (phi u) (p,w) (k,0) := by
  have d := ((phiSmooth hs h).differentiableAt (by simp)).hasFDerivAt
  have l : HasFDerivAt (fun x : Plane => (x,w)) (ContinuousLinearMap.inl ℝ Plane Par) p := hasFDerivAt_prodMk_left p w
  rw [phiEq];exact congrArg (fun T => T k) (d.comp p l).fderiv

/-- slope in terms of the second gradient -/
theorem slopeForm (hs : ContDiff ℝ ∞ u) {p : Plane} {w : Par} (h : okay u (p,w)) (k : Plane) :
    fderiv ℝ F[bend' u w] p k = fderiv ℝ opX (grd u (p,w)) (fderiv ℝ (fderiv ℝ (bend' u w)) p k) := by
  have d := ((opXSmooth h).differentiableAt (by simp)).hasFDerivAt
  have e : HasFDerivAt (fderiv ℝ (bend' u w)) (fderiv ℝ (fderiv ℝ (bend' u w)) p) p :=
    ((((bendSmooth hs w).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p).hasFDerivAt
  rw [phiEq]
  exact congrArg (fun T => T k) (HasFDerivAt.comp p (g := opX) d e).fderiv

theorem gradSlice (hs : ContDiff ℝ ∞ u) (w w' : Par) (s : ℝ) :
    fderiv ℝ (bend' u (w+s • w')) = fun x => fderiv ℝ (bend' u w) x+s • fderiv ℝ (pert w') x :=
  funext fun x => grdSlice hs w w' s x
theorem hessSlice (hs : ContDiff ℝ ∞ u) (w w' : Par) (s : ℝ) (p : Plane) :
    fderiv ℝ (fderiv ℝ (bend' u (w+s • w'))) p = fderiv ℝ (fderiv ℝ (bend' u w)) p+s • fderiv ℝ (fderiv ℝ (pert w')) p := by
  have a := ((((bendSmooth hs w).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p).hasFDerivAt
  have b := ((((pertOneSmooth w').fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p).hasFDerivAt
  rw [gradSlice hs]
  exact (a.add (b.const_smul s)).fderiv
theorem grdStay (hs : ContDiff ℝ ∞ u) {w w' : Par} {p : Plane} (z : fderiv ℝ (pert w') p = 0) (s : ℝ) :
    grd u (p,w+s • w') = grd u (p,w) := by
  rw [grdSlice hs,z]
  exact ContinuousLinearMap.ext fun x => by
    change grd u (p,w) x+s • (0:Plane) = grd u (p,w) x
    rw [smul_zero,add_zero]

/-- change of the slope along a direction that keeps the gradient at `p` -/
theorem slopeSlice (hs : ContDiff ℝ ∞ u) {w w' : Par} {p : Plane} (h : okay u (p,w))
    (z : fderiv ℝ (pert w') p = 0) (s : ℝ) (k : Plane) :
    fderiv ℝ F[bend' u (w+s • w')] p k = fderiv ℝ F[bend' u w] p k+
      s*fderiv ℝ opX (grd u (p,w)) (fderiv ℝ (fderiv ℝ (pert w')) p k) := by
  have e := grdStay hs (w := w) z s
  have h' : okay u (p,w+s • w') := by unfold okay;rw [e];exact h
  rw [slopeForm hs h',e,hessSlice hs,slopeForm hs h]
  change fderiv ℝ opX (grd u (p,w)) (fderiv ℝ (fderiv ℝ (bend' u w)) p k+s • fderiv ℝ (fderiv ℝ (pert w')) p k) = _
  rw [map_add,map_smul,smul_eq_mul]

theorem dirTop {T : Op} (g : |Y (jet 0 T)| < opX T) {j : Bool} (n : eigen8 (jet 0 T) j ≠ 0) :
    ‖topDir j (jet 0 T)‖ = 1 ∧ ‖T (topDir j (jet 0 T))‖ = opX T := by
  have z := norm_ne_zero_iff.mpr n
  have y := eigen8Top (jet 0 T) j
  rw [jetAct] at y
  unfold topDir
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ z]
  · rw [map_smul,norm_smul,y,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    unfold opX;field_simp

/-- unit image of the top direction -/
def topImg (j : Bool) (T : Op) : Plane := (opX T)⁻¹ • T (topDir j (jet 0 T))
theorem topImgUnit {T : Op} (g : |Y (jet 0 T)| < opX T) {j : Bool} (n : eigen8 (jet 0 T) j ≠ 0) :
    ‖topImg j T‖ = 1 := by
  have p := (abs_nonneg _).trans_lt g
  unfold topImg
  rw [norm_smul,(dirTop g n).2,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
theorem opXAt {T : Op} (g : |Y (jet 0 T)| < opX T) {j : Bool} (n : eigen8 (jet 0 T) j ≠ 0) (N : Op) :
    fderiv ℝ opX T N = ⟪topImg j T,N (topDir j (jet 0 T))⟫ :=
  opXDeriv ((opXSmooth g).differentiableAt (by simp)) ((abs_nonneg _).trans_lt g) (dirTop g n).1 (dirTop g n).2 N

theorem unitSum {t : Plane} (h : ‖t‖ = 1) : t 0*t 0+t 1*t 1 = 1 := by
  have := EuclideanSpace.norm_sq_eq t
  rw [h] at this
  simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs] at this
  linarith

/-- critical points of the perturbed `x` are countable -/
theorem critCount (hs : ContDiff ℝ ∞ u) :
    ∀ᵐ w : Par, {p : Plane | okay u (p,w) ∧ fderiv ℝ F[bend' u w] p = 0}.Countable := by
  let G := fun z : Plane × Par => fderiv ℝ (phi u) z (e0,0) • e0+fderiv ℝ (phi u) z (e1,0) • e1
  have sG (z) (h : okay u z) : ContDiffAt ℝ 1 G z := by
    have d : ContDiffAt ℝ 1 (fderiv ℝ (phi u)) z := (phiSmooth hs h).fderiv_right (by simp)
    exact ((d.clm_apply contDiffAt_const).smul contDiffAt_const).add ((d.clm_apply contDiffAt_const).smul contDiffAt_const)
  have := genericZeros (V := Plane) (volume : Measure Par) rfl (O := {z | okay u z}) G
    (fun z h _ => sG z h) (by
      rintro ⟨p,w⟩ h _ v
      have h : okay u (p,w) := h
      obtain ⟨j,n⟩ := eigen8Exists _ h
      let T := grd u (p,w)
      let τ := topDir j (jet 0 T)
      have uτ : ‖τ‖ = 1 := (dirTop h n).1
      have sτ := unitSum uτ
      let g := v-((v 0*τ 0+v 1*τ 1)/2) • τ
      obtain ⟨w',z,q⟩ := jetTwo p τ g (((2*Real.pi)^2)⁻¹ • topImg j T)
      have val (k : Plane) : fderiv ℝ opX T (fderiv ℝ (fderiv ℝ (pert w')) p k) = v 0*k 0+v 1*k 1 := by
        rw [opXAt h n,q,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,topImgUnit h n]
        have pi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have alg : (τ 0*k 0+τ 1*k 1)*(g 0*τ 0+g 1*τ 1)+(g 0*k 0+g 1*k 1)*(τ 0*τ 0+τ 1*τ 1) = v 0*k 0+v 1*k 1 := by
          have g0 : g 0 = v 0-((v 0*τ 0+v 1*τ 1)/2)*τ 0 := rfl
          have g1 : g 1 = v 1-((v 0*τ 0+v 1*τ 1)/2)*τ 1 := rfl
          rw [g0,g1]
          linear_combination ((v 0*k 0+v 1*k 1)-(v 0*τ 0+v 1*τ 1)*(τ 0*k 0+τ 1*k 1))*sτ
        change (wd τ k*wd g τ+wd g k*wd τ τ)*_ = _
        rw [← alg]
        unfold wd
        field_simp
      refine ⟨(0,w'),dirDeriv ((sG _ h).differentiableAt one_ne_zero) ?_⟩
      have : (fun s : ℝ => G (p,w+s • w')) = fun s => G (p,w)+s • v := by
        funext s
        have h' : okay u (p,w+s • w') := by unfold okay;rw [grdStay hs z];exact h
        unfold G
        rw [← phiPart hs h',← phiPart hs h',← phiPart hs h,← phiPart hs h,slopeSlice hs h z,slopeSlice hs h z,val,val]
        conv_rhs => rw [← planeSum v]
        ext i;fin_cases i <;> simp [e0,e1,pair]
      rw [this];exact lineDeriv _ _)
  filter_upwards [this] with w h
  refine h.mono ?_
  rintro p ⟨a,b⟩
  refine ⟨a,?_⟩
  change fderiv ℝ (phi u) (p,w) (e0,0) • e0+fderiv ℝ (phi u) (p,w) (e1,0) • e1 = 0
  rw [← phiPart hs a,← phiPart hs a,b]
  change (0:ℝ) • e0+(0:ℝ) • e1 = 0
  rw [zero_smul,zero_smul,add_zero]
#print axioms critCount
