import GCount
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey

theorem sliceLen {f h : Plane → ℝ} {p : Plane} (cf : ContDiffAt ℝ 1 f p) (ch : ContDiffAt ℝ 1 h p)
    (ind : ∀ v, fderiv ℝ f p v = 0 → fderiv ℝ h p v = 0 → v = 0) :
    ∃ U ∈ 𝓝 p, ∃ M > (0:ℝ), ∀ a t s : ℝ, 0 ≤ s →
      μH[1] {q ∈ U | f q = a ∧ |h q-t| ≤ s} ≤ ENNReal.ofReal (M*s) := by
  let Θ : Plane → ℝ × ℝ := fun q => (f q,h q)
  have cΘ : ContDiffAt ℝ 1 Θ p := cf.prodMk ch
  let l : Plane →ₗ[ℝ] ℝ × ℝ := ((fderiv ℝ f p).prod (fderiv ℝ h p)).toLinearMap
  have inj : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    exact ind v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  let e := (LinearEquiv.ofInjectiveOfFinrankEq l inj (by simp [Plane])).toContinuousLinearEquiv
  have dΘ : HasFDerivAt Θ (e : Plane →L[ℝ] ℝ × ℝ) p :=
    ((cf.differentiableAt one_ne_zero).hasFDerivAt).prodMk ((ch.differentiableAt one_ne_zero).hasFDerivAt)
  let φ := cΘ.toOpenPartialHomeomorph Θ dΘ one_ne_zero
  have cg : ContDiffAt ℝ 1 φ.symm (Θ p) := cΘ.to_localInverse dΘ one_ne_zero
  obtain ⟨M,N,hN,lip⟩ := cg.exists_lipschitzOnWith
  have ps : p ∈ φ.source := cΘ.mem_toOpenPartialHomeomorph_source dΘ one_ne_zero
  have coe : (φ : Plane → ℝ × ℝ) = Θ := cΘ.toOpenPartialHomeomorph_coe dΘ one_ne_zero
  refine ⟨φ.source ∩ Θ ⁻¹' N,Filter.inter_mem (φ.open_source.mem_nhds ps) (cΘ.continuousAt.preimage_mem_nhds hN),
    2*M+1,by positivity,fun a t s hs => ?_⟩
  let B := {y ∈ Icc (t-s) (t+s) | (a,y) ∈ N}
  have lB : LipschitzOnWith M (fun y : ℝ => φ.symm (a,y)) B := by
    intro x mx y my
    have := lip mx.2 my.2
    simpa [Prod.edist_eq] using this
  have sub : {q ∈ φ.source ∩ Θ ⁻¹' N | f q = a ∧ |h q-t| ≤ s} ⊆ (fun y : ℝ => φ.symm (a,y)) '' B := by
    rintro q ⟨⟨m,n⟩,rfl,w⟩
    have := abs_le.mp w
    refine ⟨h q,⟨⟨by linarith,by linarith⟩,n⟩,?_⟩
    change φ.symm (Θ q) = q
    rw [← coe];exact φ.left_inv m
  have b := lB.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [ENNReal.rpow_one,hausdorffMeasure_real] at b
  refine (measure_mono sub).trans (b.trans ?_)
  have v : volume B ≤ ENNReal.ofReal (2*s) := by
    refine (measure_mono (show B ⊆ Icc (t-s) (t+s) from fun _ m => m.1)).trans_eq ?_
    rw [Real.volume_Icc];congr 1;ring
  refine (mul_le_mul_right v _).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [M.2]

/-- glue local bounds near one level over the cell -/
theorem bandUniform {f : Plane → ℝ} (cf : Continuous f) {c : ℝ} {Q : Set Plane → ℝ → Prop}
    (mono : ∀ U V s r, U ⊆ V → r ≤ s → Q V s → Q U r) (join : ∀ U V r, Q U r → Q V r → Q (U ∪ V) r)
    (emp : ∀ r, Q ∅ r)
    (loc : ∀ p ∈ cell, f p = c → ∃ U ∈ 𝓝 p, ∃ r > (0:ℝ), Q (U ∩ {q | |f q-c| < r}) r) :
    ∃ r > (0:ℝ), Q (cell ∩ {q | |f q-c| < r}) r := by
  refine compactCell.induction_on (p := fun T => ∃ r > (0:ℝ), Q (T ∩ {q | |f q-c| < r}) r) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,by rw [empty_inter];exact emp _⟩
  · rintro S T sub ⟨r,hr,q⟩
    exact ⟨r,hr,mono _ _ r r (inter_subset_inter_left _ sub) le_rfl q⟩
  · rintro S T ⟨r,hr,q⟩ ⟨s,hs,q'⟩
    refine ⟨min r s,by positivity,?_⟩
    rw [union_inter_distrib_right]
    refine join _ _ _ (mono _ _ _ _ ?_ (min_le_left _ _) q) (mono _ _ _ _ ?_ (min_le_right _ _) q')
    · exact fun x m => ⟨m.1,(show |f x-c| < min r s from m.2).trans_le (min_le_left _ _)⟩
    · exact fun x m => ⟨m.1,(show |f x-c| < min r s from m.2).trans_le (min_le_right _ _)⟩
  · intro p mp
    by_cases e : f p = c
    · obtain ⟨U,hU,r,hr,q⟩ := loc p mp e
      exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,r,hr,q⟩
    · have h : 0 < |f p-c| := abs_pos.mpr (sub_ne_zero.mpr e)
      have ev : {q | |f p-c|/2 < |f q-c|} ∈ 𝓝 p :=
        (show ContinuousAt (fun q => |f q-c|) p by fun_prop).eventually (lt_mem_nhds (by linarith))
      refine ⟨_,mem_nhdsWithin_of_mem_nhds ev,|f p-c|/2,by positivity,?_⟩
      have : {q | |f p-c|/2 < |f q-c|} ∩ {q | |f q-c| < |f p-c|/2} = ∅ := by
        ext x;simp only [mem_inter_iff,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and,not_lt];exact le_of_lt
      rw [this];exact emp _

variable {u : Plane → Plane}
theorem actJac (p v : Plane) : action (jacobian u p) v = fderiv ℝ u p v := jacAct8 _ _ _

/-- one of the two explicit formulas for the top direction of a matrix -/
def topDir (j : Bool) (M : Mat) : Plane := ‖eigen8 M j‖⁻¹ • eigen8 M j

theorem topDirSmooth (hs : ContDiff ℝ ∞ u) {p : Plane} (gap : |Y (jacobian u p)| < X (jacobian u p))
    {j : Bool} (n : eigen8 (jacobian u p) j ≠ 0) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 (fun x => topDir j (jacobian u x)) x ∧ ‖topDir j (jacobian u x)‖ = 1 ∧
      ‖fderiv ℝ u x (topDir j (jacobian u x))‖ = X (jacobian u x) := by
  let v := fun x => eigen8 (jacobian u x) j
  have h : ContDiff ℝ 2 (fderiv ℝ u) :=
    (contDiff_infty_iff_fderiv.mp hs).2.of_le (by simp)
  have a (i k : Fin 2) : ContDiffAt ℝ 2 (fun x => jacobian u x i k) p := by
    fin_cases i <;> fin_cases k <;> simp [jacobian] <;> fun_prop
  have b (i) : ContDiffAt ℝ 2 (fun x => diag8 (jacobian u x) i) p :=
    (((levelSmoothTwo hs gap).pow 2).sub ((a 0 i).pow 2)).sub ((a 1 i).pow 2)
  have o : ContDiffAt ℝ 2 (fun x => off8 (jacobian u x)) p :=
    ((a 0 0).mul (a 0 1)).add ((a 1 0).mul (a 1 1))
  have sv : ContDiffAt ℝ 2 v p := by
    unfold v eigen8
    cases j
    · exact (o.smul contDiffAt_const).add ((b 0).smul contDiffAt_const)
    · exact ((b 1).smul contDiffAt_const).add (o.smul contDiffAt_const)
  let τ := fun x => ‖v x‖⁻¹ • v x
  have t : ContDiffAt ℝ 2 τ p := ((sv.norm ℝ n).inv (norm_ne_zero_iff.mpr n)).smul sv
  filter_upwards [t.eventually (by simp),sv.continuousAt.eventually_ne n] with x cx nx
  have z := norm_ne_zero_iff.mpr nx
  refine ⟨cx,?_,?_⟩
  · unfold topDir;change ‖‖v x‖⁻¹ • v x‖ = 1;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ z]
  · have y : ‖fderiv ℝ u x (v x)‖ = X (jacobian u x)*‖v x‖ := by
      rw [← jacAct8];exact eigen8Top _ _
    change ‖fderiv ℝ u x (‖v x‖⁻¹ • v x)‖ = _
    rw [map_smul,norm_smul,y,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    field_simp

/-- at `p` the slope along the top direction vanishes to second order -/
def critTau (u : Plane → Plane) (p : Plane) : Prop :=
  |Y (jacobian u p)| < X (jacobian u p) ∧ ∃ j, eigen8 (jacobian u p) j ≠ 0 ∧
    fderiv ℝ F[u] p (topDir j (jacobian u p)) = 0 ∧
    fderiv ℝ (fun x => fderiv ℝ F[u] x (topDir j (jacobian u x))) p (topDir j (jacobian u p)) = 0

theorem lineKer (l : Plane →L[ℝ] ℝ) (h : l ≠ 0) {t v : Plane} (ut : ‖t‖ = 1) (a : l t = 0) (b : l v = 0) :
    v = (t 0*v 0+t 1*v 1) • t := by
  have e (v : Plane) : l v = v 0*l e0+v 1*l e1 := by
    have : v 0 • e0 + v 1 • e1 = v := by ext i;fin_cases i <;> simp [e0,e1,pair]
    conv_lhs => rw [← this,map_add,map_smul,map_smul]
    rfl
  have ne : l e0 ≠ 0 ∨ l e1 ≠ 0 := by
    by_contra! w
    exact h (ContinuousLinearMap.ext fun v => by rw [e,w.1,w.2];simp)
  rw [e] at a b
  have n : t 0^2+t 1^2 = 1 := by
    have := EuclideanSpace.norm_sq_eq t
    rw [ut] at this
    simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs] at this
    linarith
  have z : t 0*v 1-t 1*v 0 = 0 := by
    rcases ne with w|w
    · have : l e0*(t 0*v 1-t 1*v 0) = 0 := by linear_combination v 1*a-t 1*b
      exact (mul_eq_zero.mp this).resolve_left w
    · have : l e1*(t 0*v 1-t 1*v 0) = 0 := by linear_combination -v 0*a+t 0*b
      exact (mul_eq_zero.mp this).resolve_left w
  ext i;fin_cases i
  · change v 0 = (t 0*v 0+t 1*v 1)*t 0;linear_combination -v 0*n-t 1*z
  · change v 1 = (t 0*v 0+t 1*v 1)*t 1;linear_combination -v 1*n+t 0*z

def lowSet (u : Plane → Plane) (a L : ℝ) : Set Plane := {p | X (jacobian u p) = a ∧
  ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian u p) τ‖ = a ∧ |fderiv ℝ F[u] p τ| ≤ L * ‖fderiv ℝ F[u] p‖}

set_option maxHeartbeats 800000 in
theorem lowLocal (hs : ContDiff ℝ ∞ u) {p : Plane} (g : |Y (jacobian u p)| < X (jacobian u p))
    (n : fderiv ℝ F[u] p ≠ 0) (cr : ¬critTau u p) :
    ∃ U ∈ 𝓝 p, ∃ C > (0:ℝ), ∀ a L : ℝ, 0 < L → μH[1] (U ∩ lowSet u a L) ≤ ENNReal.ofReal (C*L) := by
  obtain ⟨j,nj⟩ := eigen8Exists _ g
  let τ := fun x => topDir j (jacobian u x)
  have v : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 τ x ∧ ‖τ x‖ = 1 ∧ ‖fderiv ℝ u x (τ x)‖ = X (jacobian u x) :=
    topDirSmooth hs g nj
  have v0 := v.self_of_nhds
  have J := jacSmooth (hs.of_le (by simp) : ContDiff ℝ 1 u)
  have cX := Xc.comp J
  have sF : ContDiffAt ℝ 2 F[u] p := levelSmoothTwo hs g
  let ψ := fun x => fderiv ℝ F[u] x (τ x)
  have sψ : ContDiffAt ℝ 1 ψ p :=
    (sF.fderiv_right (m := 1) (by norm_num)).clm_apply (v0.1.of_le (by norm_num))
  let G := ‖fderiv ℝ F[u] p‖+1
  have hG : 0 < G := by positivity
  have evG : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ F[u] x‖ < G :=
    (ContDiffAt.continuousAt_fderiv sF (by simp)).norm.eventually (gt_mem_nhds (lt_add_one _))
  have evg : ∀ᶠ x in 𝓝 p, |Y (jacobian u x)| < X (jacobian u x) :=
    (isOpen_lt (Yc.comp J).abs cX).mem_nhds g
  -- on the low set the slope is small
  have low : ∀ᶠ x in 𝓝 p, ∀ a L, 0 < L → x ∈ lowSet u a L → |ψ x| ≤ L*G := by
    filter_upwards [v,evG,evg] with x a b c
    rintro _ L hL ⟨rfl,t,ut,st,bd⟩
    rw [actJac] at st
    have : 0 < X (jacobian u x) := (abs_nonneg _).trans_lt c
    have e : |ψ x| = |fderiv ℝ F[u] x t| := by
      rcases topUnique this rfl c ut a.2.1 st a.2.2 with w|w
      · unfold ψ;rw [w]
      · unfold ψ;rw [w,map_neg,abs_neg]
    rw [e]
    exact bd.trans (mul_le_mul_of_nonneg_left b.le hL.le)
  by_cases z : ψ p = 0
  · obtain ⟨U,hU,M,hM,len⟩ := sliceLen (h := ψ) (sF.of_le (by norm_num)) sψ (by
      intro w a b
      have e := lineKer _ n v0.2.1 z a
      have nz : fderiv ℝ ψ p (τ p) ≠ 0 := fun q => cr ⟨g,j,nj,z,q⟩
      rw [e,map_smul,smul_eq_mul] at b
      rw [e,(mul_eq_zero.mp b).resolve_right nz,zero_smul])
    refine ⟨_,Filter.inter_mem hU low,M*G,by positivity,fun a L hL => ?_⟩
    refine (measure_mono ?_).trans ((len a 0 (L*G) (by positivity)).trans_eq (by congr 1;ring))
    rintro x ⟨⟨m,l⟩,q⟩
    exact ⟨m,q.1,by rw [sub_zero];exact l a L hL q⟩
  · have ex : ∃ i : Fin 2, ∀ w : Plane, fderiv ℝ F[u] p w = 0 → w i = 0 → w = 0 := by
      have e (w : Plane) : fderiv ℝ F[u] p w = w 0*fderiv ℝ F[u] p e0+w 1*fderiv ℝ F[u] p e1 := by
        have : w 0 • e0 + w 1 • e1 = w := by ext i;fin_cases i <;> simp [e0,e1,pair]
        conv_lhs => rw [← this,map_add,map_smul,map_smul]
        rfl
      by_cases k : fderiv ℝ F[u] p e0 = 0
      · have k' : fderiv ℝ F[u] p e1 ≠ 0 := fun k' => n (ContinuousLinearMap.ext fun w => by rw [e,k,k'];simp)
        refine ⟨0,fun w a b => ?_⟩
        rw [e,k,mul_zero,zero_add] at a
        have := (mul_eq_zero.mp a).resolve_right k'
        ext i;fin_cases i <;> simp [*]
      · refine ⟨1,fun w a b => ?_⟩
        rw [e,b,zero_mul,add_zero] at a
        have := (mul_eq_zero.mp a).resolve_right k
        ext i;fin_cases i <;> simp [*]
    obtain ⟨i,ind⟩ := ex
    let P : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    obtain ⟨U,hU,M,hM,len⟩ := sliceLen (h := fun x : Plane => x i) (sF.of_le (by norm_num))
      (P.contDiff.contDiffAt) (by
      intro w a b
      refine ind w a ?_
      have : fderiv ℝ (fun x : Plane => x i) p = P := P.fderiv
      rw [this] at b;exact b)
    have m0 : 0 < |ψ p|/2 := by have := abs_pos.mpr z;positivity
    have evψ : ∀ᶠ x in 𝓝 p, |ψ p|/2 < |ψ x| :=
      sψ.continuousAt.abs.eventually (lt_mem_nhds (by linarith))
    refine ⟨_,Filter.inter_mem (Filter.inter_mem hU low) (Filter.inter_mem evψ (ball_mem_nhds p one_pos)),
      M*G/(|ψ p|/2),by positivity,fun a L hL => ?_⟩
    by_cases big : |ψ p|/2 ≤ L*G
    · refine (measure_mono ?_).trans ((len a (p i) 1 zero_le_one).trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro x ⟨⟨⟨m,l⟩,_,b⟩,q⟩
        exact ⟨m,q.1,(coordDist x p i).trans (mem_ball.mp b).le⟩
      · rw [mul_one,div_mul_eq_mul_div,le_div_iff₀ m0]
        nlinarith
    · have : U ∩ {x | ∀ a L, 0 < L → x ∈ lowSet u a L → |ψ x| ≤ L*G} ∩
        ({x | |ψ p|/2 < |ψ x|} ∩ ball p 1) ∩ lowSet u a L = ∅ := by
        ext x;simp only [mem_empty_iff_false,iff_false]
        rintro ⟨⟨⟨_,l⟩,k,_⟩,q⟩
        exact big ((show |ψ p|/2 < |ψ x| from k).le.trans (l a L hL q))
      rw [this,measure_empty];exact bot_le
#print axioms lowLocal
#print axioms sliceLen
#print axioms bandUniform
