import MOut
import LDepth
import LUniform
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ}

def tauImg (u : Plane → Plane) (c : ℝ) (s : Plane) : Plane := c⁻¹ • fderiv ℝ u s (tauOut u s)
def psiOut (u : Plane → Plane) (s : Plane) : ℝ := -fderiv ℝ F[u] s (tauOut u s)

/-- data of the inward patch -/
structure Inward (u : Plane → Plane) (K S : Set Plane) (c γ : ℝ) (P P₀ : Set Plane) (L : Plane → ℝ) : Prop where
  crv : Curve u K S c
  kP : IsCompact P
  k₀ : IsCompact P₀
  PP : P ⊆ P₀
  P₀S : P₀ ⊆ S
  P₀K : P₀ ⊆ K
  cL : ContinuousOn L P₀
  two : TwoSided F[u] c P P₀
  far : ∀ y ∈ P₀, ∃ q ∈ K, y ≠ q ∧ slack u c y q = 0 ∧ levelDir u y q ≤ 0 ∧ tilt u c y q ≤ 0 ∧ dist y q = L y
  top : ∀ y ∈ P₀, ∀ q ∈ K, y ≠ q → slack u c y q = 0 → levelDir u y q ≤ 0 → tilt u c y q ≤ 0 → dist y q ≤ L y
  tan : ∀ s ∈ P, TangentTight u K c F[u] s
  noOut : ∀ s ∈ P, ∀ q ∈ K, s ≠ q → slack u c s q = 0 → tilt u c s q ≤ γ → levelDir u s q < 0
  lock : ∀ s ∈ S, TangentTight u K c F[u] s →
    ∀ r ∈ K, s ≠ r → slack u c s r = 0 → levelDir u s r ≤ 0 → tilt u c s r ≤ 0 →
    ∀ q ∈ K, s ≠ q → slack u c s q = 0 → levelDir u s q ≤ 0 → tilt u c s q ≤ γ →
      rayDir s q = rayDir s r ∧ rayDir (u s) (u q) = rayDir (u s) (u r)

variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

theorem Inward.partner (h : Inward u K S c γ P P₀ L) {s : Plane} (m : s ∈ P) {q : Plane} (mq : q ∈ K)
    (n : s ≠ q) (sl : slack u c s q = 0) (t : tilt u c s q ≤ γ) :
    rayDir s q = tauOut u s ∧ rayDir (u s) (u q) = tauImg u c s ∧ dist s q ≤ L s := by
  have C := h.crv
  obtain ⟨r,mr,nr,sr,lr,tr,_⟩ := h.far s (h.PP m)
  have d := h.noOut s m q mq n sl t
  obtain ⟨a,b⟩ := h.lock s (h.P₀S (h.PP m)) (h.tan s m) r mr nr sr lr tr q mq n sl d.le t
  obtain ⟨e,f⟩ := C.inDir (h.P₀S (h.PP m)) nr sr lr tr
  have g : rayDir (u s) (u q) = tauImg u c s := by
    unfold tauImg;rw [← e,f,smul_smul,inv_mul_cancel₀ C.cp.ne',one_smul,b]
  refine ⟨a.trans e,g,?_⟩
  refine h.top s (h.PP m) q mq n sl d.le ?_
  unfold tilt at tr ⊢
  rw [a,b];exact tr

theorem Curve.imgCont (h : Curve u K S c) : ContinuousOn (tauImg u c) S := by
  have cd := h.hs.continuous_fderiv (by simp)
  have a : ContinuousOn (fun s => fderiv ℝ u s (tauOut u s)) S := cd.continuousOn.clm_apply h.tauCont
  exact a.const_smul c⁻¹

theorem Curve.imgUnit (h : Curve u K S c) {s : Plane} (m : s ∈ S) : ‖tauImg u c s‖ = 1 := by
  unfold tauImg
  rw [norm_smul,(h.tauSpec m).2.1,norm_inv,Real.norm_eq_abs,abs_of_pos h.cp,inv_mul_cancel₀ h.cp.ne']

theorem Curve.psiCont (h : Curve u K S c) : ContinuousOn (psiOut u) S := fun s m =>
  ((((h.sm s m).continuousAt_fderiv (by simp)).clm_apply (h.tauSmooth m).continuousAt).neg).continuousWithinAt

theorem Inward.close (h : Inward u K S c γ P P₀ L) {a : ℝ} (ha : 0 < a) (R : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ b > (0:ℝ), ∀ z ∈ thickPairs u K P c γ a R, pairError u c z < b →
      dist (rayDir z.2.1 z.2.2) (tauOut u z.1) < η ∧
      dist (rayDir (u z.2.1) (u z.2.2)) (tauImg u c z.1) < η ∧ dist z.2.1 z.2.2 ≤ L z.1+η := by
  have C := h.crv
  have PS := h.PP.trans h.P₀S
  obtain ⟨b1,hb1,l⟩ := lengthBound (c := c) (γ := γ) C.hs C.hk.1 h.kP ha R (h.cL.mono h.PP)
    (fun s m q mq n sl t => (h.partner m mq n sl t).2.2) η he
  have t := thickCompact (c := c) (γ := γ) (R := R) C.hs C.hk.1 h.kP ha
  have hu := C.hs.continuous
  have f : Continuous (pairError u c) := by unfold pairError slack; fun_prop
  let g := fun z : Plane × Plane × Plane => max (dist (rayDir z.2.1 z.2.2) (tauOut u z.1))
    (dist (rayDir (u z.2.1) (u z.2.2)) (tauImg u c z.1))
  have cg : ContinuousOn g (thickPairs u K P c γ a R) := by
    have fs : MapsTo (Prod.fst : Plane × Plane × Plane → Plane) (thickPairs u K P c γ a R) S := fun z m => PS m.1
    have c1 : ContinuousOn (fun z : Plane × Plane × Plane => tauOut u z.1) (thickPairs u K P c γ a R) :=
      C.tauCont.comp continuousOn_fst fs
    have c2 : ContinuousOn (fun z : Plane × Plane × Plane => tauImg u c z.1) (thickPairs u K P c γ a R) :=
      C.imgCont.comp continuousOn_fst fs
    have c3 : ContinuousOn (fun z : Plane × Plane × Plane => rayDir z.2.1 z.2.2) (thickPairs u K P c γ a R) := by
      intro z m
      have n := (ha.trans_le m.2.2.2.1).ne'
      apply ContinuousAt.continuousWithinAt
      unfold rayDir;fun_prop
    have c4 : ContinuousOn (fun z : Plane × Plane × Plane => rayDir (u z.2.1) (u z.2.2)) (thickPairs u K P c γ a R) := by
      intro z m
      have n := (ha.trans_le m.2.2.2.2.1).ne'
      apply ContinuousAt.continuousWithinAt
      unfold rayDir;fun_prop
    exact ContinuousOn.sup (fun z m => (c3 z m).dist (c1 z m)) (fun z m => (c4 z m).dist (c2 z m))
  have cl : IsCompact (thickPairs u K P c γ a R ∩ g ⁻¹' Ici η) :=
    t.of_isClosed_subset (cg.preimage_isClosed_of_isClosed t.isClosed isClosed_Ici) inter_subset_left
  obtain ⟨b,hb,w⟩ := compactThreshold cl f.continuousOn (by
      rintro z ⟨m,out⟩
      by_contra! le
      obtain ⟨e,p,q,n,sl,y⟩ := pairLimit m ha le
      obtain ⟨x1,x2,_⟩ := h.partner m.1 q n sl y
      have : g z = 0 := by unfold g;rw [e,x1,x2,dist_self,dist_self,max_self]
      have := mem_preimage.mp out
      rw [mem_Ici] at this
      linarith)
  refine ⟨min b b1,lt_min hb hb1,?_⟩
  intro z m e
  have k : g z < η := by
    by_contra! j
    exact (e.trans_le (min_le_left _ _)).not_ge (w z ⟨m,j⟩)
  exact ⟨(le_max_left _ _).trans_lt k,(le_max_right _ _).trans_lt k,l z m (e.trans_le (min_le_right _ _))⟩

/-- the full level set in a large ball, used as reference set for the uniform estimates -/
theorem Curve.big (h : Curve u K S c) (R : ℝ) :
    let T := closedBall (0:Plane) R ∩ {x | X (jacobian u x) = c}
    IsCompact T ∧ (∀ x ∈ T, |Y (jacobian u x)| < X (jacobian u x)) ∧
      ∃ m > (0:ℝ), ∀ x ∈ T, m ≤ ‖fderiv ℝ F[u] x‖ := by
  intro T
  have k : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_eq h.cf continuous_const)
  have g (x) (m : x ∈ T) : |Y (jacobian u x)| < X (jacobian u x) := (h.n1 x m.2).trans_eq (Eq.symm m.2)
  exact ⟨k,g,compactThreshold k (fun x m =>
    (((levelSmoothTwo h.hs (g x m)).continuousAt_fderiv (by simp)).norm).continuousWithinAt) (fun x m => h.n2 x m.2)⟩

/-- foot of a point along its own segment, with curve points of `P₀` on both sides -/
theorem Inward.foot (h : Inward u K S c γ P P₀ L) {κ : ℝ} (hκ : 0 < κ) : ∃ Q > (0:ℝ), ∀ θ > (0:ℝ),
    ∃ b > (0:ℝ), ∀ s ∈ P, ∀ p t : Plane, dist p s < b → ‖t‖ = 1 → dist t (tauOut u s) < b →
      0 < c-X (jacobian u p) → κ*dist p s ≤ c-X (jacobian u p) →
      ∃ d > (0:ℝ), ∃ x : Plane, d ≤ θ ∧ p = x+d • t ∧ X (jacobian u x) = c ∧ dist x s ≤ Q*d ∧
        c-X (jacobian u p) ≤ Q*d ∧
        ∃ y ∈ P₀, ∃ z ∈ P₀, dist y x ≤ θ*d ∧ dist z x ≤ θ*d ∧
          areaSign 0 (levelNormal F[u] x) (y-x) < 0 ∧ 0 < areaSign 0 (levelNormal F[u] x) (z-x) := by
  have C := h.crv
  obtain ⟨δ,hd,A,hA,ft⟩ := C.foot
  let Q := A/κ+1+A
  have hQ : 0 < Q := by positivity
  refine ⟨Q,hQ,?_⟩
  intro θ hθ
  obtain ⟨d2,hd2,tw⟩ := h.two (θ/Q) (by positivity)
  let e := min θ (d2/(2*Q))
  have he : 0 < e := by positivity
  refine ⟨min δ (e/(A*A)),by positivity,?_⟩
  intro s ms p t dp ut dt gp lo
  obtain ⟨up,r,r0,r1,r2,eq⟩ := ft s (h.P₀S (h.PP ms)) p t (dp.trans_le (min_le_left _ _)) ut
    (dt.trans_le (min_le_left _ _)) gp.le
  have a2 := dp.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at a2
  set G := c-X (jacobian u p)
  have rpos : 0 < r := by
    by_contra! w
    have := r2.trans (mul_nonpos_of_nonneg_of_nonpos hA.le w)
    linarith
  have re : r ≤ e := by nlinarith [mul_le_mul_of_nonneg_left up hA.le]
  let x := p-r • t
  have dps : dist p s ≤ A/κ*r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hκ];linarith
  have dx : dist x s ≤ Q*r := by
    have w := dist_triangle x p s
    have : dist x p = r := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,ut,mul_one,Real.norm_eq_abs,abs_of_nonneg r0]
    unfold Q;nlinarith
  have qr : Q*r < d2 := by
    have := re.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨y,my,z,mz,dy,dz,oy,oz⟩ := tw s ms x eq (Q*r) ⟨by positivity,qr⟩ dx
  have er : θ/Q*(Q*r) = θ*r := by field_simp
  rw [er] at dy dz
  refine ⟨r,rpos,x,re.trans (min_le_left _ _),(sub_add_cancel _ _).symm,eq,dx,?_,y,my,z,mz,dy,dz,oy,oz⟩
  refine r2.trans (mul_le_mul_of_nonneg_right ?_ r0)
  unfold Q
  have : 0 < A/κ := by positivity
  linarith
#print axioms Inward.partner
#print axioms Inward.close
#print axioms Inward.foot
