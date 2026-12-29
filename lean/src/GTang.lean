import GCrit
import GLevel
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
attribute [local irreducible] pert emb wave
variable {u : Plane → Plane} {j : Bool}

abbrev Hes := Plane →L[ℝ] Op
def okJ (j : Bool) (T : Op) : Prop := |Y (jet 0 T)| < opX T ∧ eigen8 (jet 0 T) j ≠ 0
theorem dirSmooth {T : Op} (h : okJ j T) : ContDiffAt ℝ ∞ (fun T : Op => topDir j (jet 0 T)) T := by
  have e := eigenSmooth h.1 j
  exact ((e.norm ℝ h.2).inv (norm_ne_zero_iff.mpr h.2)).smul e

/-- slope in the top direction, in terms of the first two gradients -/
def Xg {O : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O] (f : O → ℝ) (t : O → Plane) (q : O × (Plane →L[ℝ] O)) : ℝ :=
  fderiv ℝ f q.1 (q.2 (t q.1))
theorem xiShift {O : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O] {f : O → ℝ} {t : O → Plane} {T : O}
    (sf : ContDiffAt ℝ ∞ f T) (st : ContDiffAt ℝ ∞ t T) {D D' : Plane → O} {E E' : Plane → Plane →L[ℝ] O}
    {L : Plane →L[ℝ] O} {N M : Plane →L[ℝ] Plane →L[ℝ] O} {p : Plane} {s : ℝ}
    (hD : HasFDerivAt D L p) (hD' : HasFDerivAt D' L p) (hE : HasFDerivAt E N p) (hE' : HasFDerivAt E' (N+s • M) p)
    (a : D p = T) (a' : D' p = T) (e : E' p = E p) (k : Plane) :
    fderiv ℝ (fun x => fderiv ℝ f (D' x) (E' x (t (D' x)))) p k =
      fderiv ℝ (fun x => fderiv ℝ f (D x) (E x (t (D x)))) p k+s*fderiv ℝ f T (M k (t T)) := by
  have sm (B) : ContDiffAt ℝ ∞ (Xg f t) (T,B) :=
    ((sf.fderiv_right (m := ∞) (by simp)).comp (T,B) contDiffAt_fst).clm_apply
      (contDiffAt_snd.clm_apply (st.comp (T,B) contDiffAt_fst))
  have dm (B) := ((sm B).differentiableAt (by simp)).hasFDerivAt
  have part (B : Plane →L[ℝ] O) : fderiv ℝ (Xg f t) (T,E p) (0,B) = fderiv ℝ f T (B (t T)) := by
    refine dirDeriv ((sm _).differentiableAt (by simp)) ?_
    have : (fun s : ℝ => Xg f t (T,E p+s • B)) = fun s => Xg f t (T,E p)+s • fderiv ℝ f T (B (t T)) := by
      funext s
      change fderiv ℝ f T (E p (t T)+s • B (t T)) = _
      rw [map_add,map_smul];rfl
    rw [this];exact lineDeriv _ _
  have c : HasFDerivAt (Xg f t) (fderiv ℝ (Xg f t) (T,E p)) (D p,E p) := by rw [a];exact dm _
  have c' : HasFDerivAt (Xg f t) (fderiv ℝ (Xg f t) (T,E p)) (D' p,E' p) := by rw [a',e];exact dm _
  have r := congrArg (fun T => T k) (HasFDerivAt.comp p c (hD.prodMk hE)).fderiv
  have r' := congrArg (fun T => T k) (HasFDerivAt.comp p c' (hD'.prodMk hE')).fderiv
  change fderiv ℝ (fun x => fderiv ℝ f (D x) (E x (t (D x)))) p k = fderiv ℝ (Xg f t) (T,E p) (L k,N k) at r
  change fderiv ℝ (fun x => fderiv ℝ f (D' x) (E' x (t (D' x)))) p k = fderiv ℝ (Xg f t) (T,E p) (L k,N k+s • M k) at r'
  have sp : ((L k,N k+s • M k) : O × (Plane →L[ℝ] O)) = (L k,N k)+s • ((0:O),M k) := by
    ext1
    · change L k = L k+s • (0:O);rw [smul_zero,add_zero]
    · rfl
  rw [r,r',sp,map_add,map_smul,part];rfl

def dirZ (u : Plane → Plane) (j : Bool) (z : Plane × Par) : Plane := topDir j (jet 0 (grd u z))
def phiT (u : Plane → Plane) (j : Bool) (z : Plane × Par) : ℝ := fderiv ℝ (phi u) z (dirZ u j z,0)

theorem dirZSmooth (hs : ContDiff ℝ ∞ u) {z : Plane × Par} (h : okJ j (grd u z)) : ContDiffAt ℝ ∞ (dirZ u j) z :=
  (dirSmooth h).comp z (grdSmooth hs).contDiffAt
theorem phiTSmooth (hs : ContDiff ℝ ∞ u) {z : Plane × Par} (h : okJ j (grd u z)) : ContDiffAt ℝ ∞ (phiT u j) z :=
  ((phiSmooth hs h.1).fderiv_right (m := ∞) (by simp)).clm_apply ((dirZSmooth hs h).prodMk contDiffAt_const)
theorem phiTForm (hs : ContDiff ℝ ∞ u) {p : Plane} {w : Par} (h : okay u (p,w)) :
    phiT u j (p,w) = fderiv ℝ opX (fderiv ℝ (bend' u w) p) (fderiv ℝ (fderiv ℝ (bend' u w)) p
      (topDir j (jet 0 (fderiv ℝ (bend' u w) p)))) := by
  unfold phiT;rw [← phiPart hs h,slopeForm hs h];rfl

theorem phiTPart (hs : ContDiff ℝ ∞ u) {p : Plane} {w : Par} (h : okJ j (grd u (p,w))) (k : Plane) :
    fderiv ℝ (fun x => phiT u j (x,w)) p k = fderiv ℝ (phiT u j) (p,w) (k,0) := by
  have d := ((phiTSmooth hs h).differentiableAt (by simp)).hasFDerivAt
  have l : HasFDerivAt (fun x : Plane => (x,w)) (ContinuousLinearMap.inl ℝ Plane Par) p := hasFDerivAt_prodMk_left p w
  exact congrArg (fun T => T k) (d.comp p l).fderiv

theorem okNear (hs : ContDiff ℝ ∞ u) {p : Plane} {w : Par} (h : okay u (p,w)) : ∀ᶠ x in 𝓝 p, okay u (x,w) :=
  (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually (okayOpen hs h)

theorem secondForm (hs : ContDiff ℝ ∞ u) {p : Plane} {w : Par} (h : okay u (p,w)) :
    (fun x => phiT u j (x,w)) =ᶠ[𝓝 p] fun x => fderiv ℝ opX (fderiv ℝ (bend' u w) x)
      (fderiv ℝ (fderiv ℝ (bend' u w)) x (topDir j (jet 0 (fderiv ℝ (bend' u w) x)))) := by
  filter_upwards [okNear hs h] with x hx using phiTForm hs hx

theorem thirdSlice (hs : ContDiff ℝ ∞ u) (w w' : Par) (s : ℝ) (p : Plane) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (bend' u (w+s • w')))) p =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (bend' u w))) p+s • fderiv ℝ (fderiv ℝ (fderiv ℝ (pert w'))) p := by
  have a := ((((((bendSmooth hs w).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))).differentiable (by simp)) p).hasFDerivAt
  have b := ((((((pertOneSmooth w').fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))).differentiable (by simp)) p).hasFDerivAt
  rw [show fderiv ℝ (fderiv ℝ (bend' u (w+s • w'))) = fun x => fderiv ℝ (fderiv ℝ (bend' u w)) x+s • fderiv ℝ (fderiv ℝ (pert w')) x
    from funext fun x => hessSlice hs w w' s x]
  exact (a.add (b.const_smul s)).fderiv

def GT (u : Plane → Plane) (j : Bool) (z : Plane × Par) : Plane :=
  phiT u j z • e0+fderiv ℝ (phiT u j) z (dirZ u j z,0) • e1
theorem GTSmooth (hs : ContDiff ℝ ∞ u) {z : Plane × Par} (h : okJ j (grd u z)) : ContDiffAt ℝ 1 (GT u j) z := by
  have a : ContDiffAt ℝ 1 (phiT u j) z := (phiTSmooth hs h).of_le (by simp)
  have b : ContDiffAt ℝ 1 (fderiv ℝ (phiT u j)) z := (phiTSmooth hs h).fderiv_right (by simp)
  have c : ContDiffAt ℝ 1 (dirZ u j) z := (dirZSmooth hs h).of_le (by simp)
  exact (a.smul contDiffAt_const).add ((b.clm_apply (c.prodMk contDiffAt_const)).smul contDiffAt_const)

/-- first direction: the first component moves -/
theorem moveOne (hs : ContDiff ℝ ∞ u) {p : Plane} {w : Par} (h : okJ j (grd u (p,w))) :
    ∃ w' : Par, ∃ a : ℝ, a ≠ 0 ∧ fderiv ℝ (phiT u j) (p,w) (0,w') = a := by
  let T := grd u (p,w)
  let τ := topDir j (jet 0 T)
  have sτ := unitSum (dirTop h.1 h.2).1
  obtain ⟨w',z,q⟩ := jetTwo p τ τ (topImg j T)
  refine ⟨w',2*(2*Real.pi)^2,by positivity,dirDeriv ((phiTSmooth hs h).differentiableAt (by simp)) ?_⟩
  have val : fderiv ℝ opX T (fderiv ℝ (fderiv ℝ (pert w')) p τ) = 2*(2*Real.pi)^2 := by
    rw [opXAt h.1 h.2,q,real_inner_smul_right,real_inner_self_eq_norm_sq,topImgUnit h.1 h.2]
    have : wd τ τ = 2*Real.pi := by
      change 2*Real.pi*(τ 0*τ 0+τ 1*τ 1) = _
      rw [show τ 0*τ 0+τ 1*τ 1 = 1 from sτ,mul_one]
    change (wd τ τ*wd τ τ+wd τ τ*wd τ τ)*1^2 = _
    rw [this];ring
  have : (fun s : ℝ => phiT u j (p,w+s • w')) = fun s => phiT u j (p,w)+s • (2*(2*Real.pi)^2) := by
    funext s
    have e := grdStay hs (w := w) z s
    have h' : okay u (p,w+s • w') := by unfold okay;rw [e];exact h.1
    unfold phiT dirZ
    rw [← phiPart hs h',← phiPart hs h.1,e,slopeSlice hs h.1 z]
    change _+s*fderiv ℝ opX T (fderiv ℝ (fderiv ℝ (pert w')) p τ) = _
    rw [val];rfl
  rw [this];exact lineDeriv _ _

/-- second direction: only the second component moves -/
theorem moveTwo (hs : ContDiff ℝ ∞ u) {p : Plane} {w : Par} (h : okJ j (grd u (p,w))) :
    ∃ w' : Par, ∃ b : ℝ, b ≠ 0 ∧ fderiv ℝ (GT u j) (p,w) (0,w') = b • e1 := by
  let T := grd u (p,w)
  let τ := topDir j (jet 0 T)
  have sτ := unitSum (dirTop h.1 h.2).1
  obtain ⟨w',z,z2,q⟩ := jetThree p τ (topImg j T)
  refine ⟨w',6*(2*Real.pi)^3,by positivity,dirDeriv ((GTSmooth hs h).differentiableAt one_ne_zero) ?_⟩
  have val : fderiv ℝ opX T (fderiv ℝ (fderiv ℝ (fderiv ℝ (pert w'))) p τ τ) = 6*(2*Real.pi)^3 := by
    rw [opXAt h.1 h.2,q,real_inner_smul_right,real_inner_self_eq_norm_sq,topImgUnit h.1 h.2]
    have : wd τ τ = 2*Real.pi := by
      change 2*Real.pi*(τ 0*τ 0+τ 1*τ 1) = _
      rw [show τ 0*τ 0+τ 1*τ 1 = 1 from sτ,mul_one]
    change (6*wd τ τ*wd τ τ*wd τ τ)*1^2 = _
    rw [this];ring
  have : (fun s : ℝ => GT u j (p,w+s • w')) = fun s => GT u j (p,w)+s • ((6*(2*Real.pi)^3) • e1) := by
    funext s
    have e := grdStay hs (w := w) z s
    have h' : okJ j (grd u (p,w+s • w')) := by rw [e];exact h
    have e2 : fderiv ℝ (fderiv ℝ (bend' u (w+s • w'))) p = fderiv ℝ (fderiv ℝ (bend' u w)) p := by
      rw [hessSlice hs,z2]
      refine ContinuousLinearMap.ext fun x => ?_
      refine ContinuousLinearMap.ext fun y => ?_
      change fderiv ℝ (fderiv ℝ (bend' u w)) p x y+s • (0:Plane) = fderiv ℝ (fderiv ℝ (bend' u w)) p x y
      rw [smul_zero,add_zero]
    have e1' : fderiv ℝ (bend' u (w+s • w')) p = fderiv ℝ (bend' u w) p := e
    have t : dirZ u j (p,w+s • w') = τ := by unfold dirZ;rw [e]
    have t0 : dirZ u j (p,w) = τ := rfl
    have A : phiT u j (p,w+s • w') = phiT u j (p,w) := by rw [phiTForm hs h'.1,phiTForm hs h.1,e1',e2]
    have B : fderiv ℝ (phiT u j) (p,w+s • w') (τ,0) = fderiv ℝ (phiT u j) (p,w) (τ,0)+s*(6*(2*Real.pi)^3) := by
      rw [← phiTPart hs h',← phiTPart hs h,(secondForm hs h'.1).fderiv_eq,(secondForm hs h.1).fderiv_eq,← val]
      have sD (w) : ContDiff ℝ ∞ (fderiv ℝ (bend' u w)) := (bendSmooth hs w).fderiv_right (by simp)
      have sE (w) : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (bend' u w))) := (sD w).fderiv_right (by simp)
      have dD (w) := (((sD w).differentiable (by simp)) p).hasFDerivAt
      have dE (w) := (((sE w).differentiable (by simp)) p).hasFDerivAt
      have d1 := dD (w+s • w')
      have d2 := dE (w+s • w')
      rw [e2] at d1
      rw [thirdSlice hs] at d2
      exact xiShift (opXSmooth h.1) (dirSmooth h) (dD w) d1 (dE w) d2 rfl e1' e2 τ
    unfold GT
    rw [t,t0,A,B,add_smul,mul_smul,add_assoc]
  rw [this];exact lineDeriv _ _

theorem tangCount (hs : ContDiff ℝ ∞ u) (j : Bool) :
    ∀ᵐ w : Par, {p : Plane | okJ j (grd u (p,w)) ∧ GT u j (p,w) = 0}.Countable :=
  genericZeros (V := Plane) (volume : Measure Par) rfl (O := {z | okJ j (grd u z)}) (GT u j)
    (fun z h _ => GTSmooth hs h) (by
      rintro ⟨p,w⟩ h _ v
      have h : okJ j (grd u (p,w)) := h
      obtain ⟨w₁,a,a0,m₁⟩ := moveOne hs h
      obtain ⟨w₂,b,b0,m₂⟩ := moveTwo hs h
      let D := fderiv ℝ (GT u j) (p,w)
      have first : (D (0,w₁)) 0 = a := by
        have l := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp (p,w)
          ((GTSmooth hs h).differentiableAt one_ne_zero).hasFDerivAt
        have e : (fun z => (GT u j z) 0) = phiT u j := by
          funext z;simp [GT,e0,e1,pair]
        rw [← m₁,← e];exact (congrArg (fun T => T ((0:Plane),w₁)) l.fderiv).symm
      let r := v 0/a
      let c := (v 1-r*(D (0,w₁)) 1)/b
      refine ⟨r • ((0:Plane),w₁)+c • ((0:Plane),w₂),?_⟩
      change D _ = v
      rw [map_add,map_smul,map_smul,show D (0,w₂) = b • e1 from m₂]
      ext i;fin_cases i
      · change r*(D (0,w₁)) 0+c*(b*e1 0) = v 0
        rw [first,show e1 0 = 0 by simp [e1,pair]];simp only [r];field_simp;ring
      · change r*(D (0,w₁)) 1+c*(b*e1 1) = v 1
        rw [show e1 1 = 1 by simp [e1,pair]];simp only [c];field_simp;ring)

/-- degenerate tangency points are countable -/
theorem critTauCount (hs : ContDiff ℝ ∞ u) : ∀ᵐ w : Par, {p : Plane | critTau (bend' u w) p}.Countable := by
  filter_upwards [tangCount hs true,tangCount hs false] with w a b
  refine (a.union b).mono ?_
  rintro p ⟨g,j,n,x,y⟩
  have g' : okay u (p,w) := okayEq.mpr g
  have E (x) : jacobian (bend' u w) x = jet 0 (grd u (x,w)) := jacJet _ _
  have o : okJ j (grd u (p,w)) := ⟨g',by rw [← E];exact n⟩
  have z : GT u j (p,w) = 0 := by
    have A : phiT u j (p,w) = 0 := by unfold phiT dirZ;rw [← phiPart hs g',← E];exact x
    have B : fderiv ℝ (phiT u j) (p,w) (dirZ u j (p,w),0) = 0 := by
      rw [← phiTPart hs o,← y]
      have e : (fun x => phiT u j (x,w)) =ᶠ[𝓝 p] fun x => fderiv ℝ F[bend' u w] x (topDir j (jacobian (bend' u w) x)) := by
        filter_upwards [okNear hs g'] with x hx
        unfold phiT dirZ;rw [← phiPart hs hx,E]
      rw [e.fderiv_eq];unfold dirZ;rw [E]
    unfold GT;rw [A,B];change (0:ℝ) • e0+(0:ℝ) • e1 = 0;rw [zero_smul,zero_smul,add_zero]
  cases j
  · exact Or.inr ⟨o,z⟩
  · exact Or.inl ⟨o,z⟩
#print axioms critTauCount
