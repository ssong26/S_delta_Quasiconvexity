import MEndB
import LSpeed
import JTransfer
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

theorem Curve.chartTransverse (h : Curve u K S c) {s₀ : Plane} (m₀ : s₀ ∈ S) (g : ArcChart F[u] s₀) :
    ∃ ρ > (0:ℝ), ∃ m > (0:ℝ), ρ ≤ g.r ∧ ∀ w ∈ ball (s₀ g.i) ρ, ∀ y ∈ ball (s₀ g.i) ρ,
      m*|w-y| ≤ |areaSign 0 (tauOut u (g.σ y)) (g.σ w-g.σ y)| := by
  have w₀ : s₀ g.i ∈ ball (s₀ g.i) g.r := mem_ball_self g.hr
  have e₀ : g.σ (s₀ g.i) = s₀ := g.back s₀ (by rw [dist_self];exact g.hr) rfl
  have a₀ := h.alphaPos m₀ g w₀ (by rw [e₀];exact m₀)
  have cσ := (g.smooth _ w₀).1
  let T := deriv g.σ (s₀ g.i)
  let τ := tauOut u s₀
  have eα : rayAlpha g.σ (tauOut u ∘ g.σ) (s₀ g.i) = |areaSign 0 τ T| := by
    unfold rayAlpha
    rw [areaAnti,abs_neg,Function.comp_apply,e₀]
  rw [eα] at a₀
  set α := |areaSign 0 τ T|
  have st : HasStrictDerivAt g.σ T (s₀ g.i) :=
    cσ.hasStrictDerivAt (cσ.differentiableAt (by simp)).hasDerivAt (by simp)
  let e := min 1 (α/(4*(‖T‖+2)))
  have he : 0 < e := by positivity
  have sd := st.isLittleO.def he
  rw [nhds_prod_eq] at sd
  obtain ⟨V,mV,hV⟩ := Filter.mem_prod_same_iff.mp sd
  have cN : ∀ᶠ w in 𝓝 (s₀ g.i), dist (tauOut u (g.σ w)) τ < e := by
    have q : ContinuousAt (fun w => tauOut u (g.σ w)) (s₀ g.i) :=
      ContinuousAt.comp (g := tauOut u) (f := g.σ) (by rw [e₀];exact h.tauAt s₀ m₀) cσ.continuousAt
    have := (Metric.continuousAt_iff'.mp q) e he
    rwa [e₀] at this
  obtain ⟨r1,h1,b1⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem mV cN)
  refine ⟨min r1 g.r,lt_min h1 g.hr,α/2,by positivity,min_le_right _ _,?_⟩
  intro w hw y hy
  have m1 := b1 (ball_subset_ball (min_le_left _ _) hw)
  have m2 := b1 (ball_subset_ball (min_le_left _ _) hy)
  have a : ‖g.σ w-g.σ y-(w-y) • T‖ ≤ e * |w-y| := by
    have := hV (mk_mem_prod m1.1 m2.1)
    simpa using this
  have uτ : ‖τ‖ = 1 := (h.tauSpec m₀).1
  have l : ‖g.σ w-g.σ y‖ ≤ (‖T‖+1) * |w-y| := by
    have b' := norm_add_le (g.σ w-g.σ y-(w-y) • T) ((w-y) • T)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs] at b'
    have : e * |w-y| ≤ 1 * |w-y| := by gcongr;exact min_le_left _ _
    linarith
  have x1 := areaBound (tauOut u (g.σ y)-τ) (g.σ w-g.σ y)
  have x2 := areaBound τ (g.σ w-g.σ y-(w-y) • T)
  rw [areaSubL,← dist_eq_norm] at x1
  rw [areaSubR,areaSmulR,uτ,one_mul] at x2
  have x3 := x1.trans (mul_le_mul m2.2.le l (norm_nonneg _) he.le)
  set Q := areaSign 0 (tauOut u (g.σ y)) (g.σ w-g.σ y)
  set Q' := areaSign 0 τ (g.σ w-g.σ y)
  have e2 : e*(4*(‖T‖+2)) ≤ α := by
    have : e ≤ α/(4*(‖T‖+2)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have t1 := abs_sub_abs_le_abs_sub ((w-y)*areaSign 0 τ T) Q
  have t2 := abs_sub_le ((w-y)*areaSign 0 τ T) Q' Q
  rw [abs_sub_comm _ Q',abs_sub_comm Q' Q] at t2
  rw [abs_mul] at t1
  have x4 := x2.trans a
  have e3 := mul_le_mul_of_nonneg_right e2 (abs_nonneg (w-y))
  have e4 : 0 ≤ e * |w-y| := by positivity
  have e5 : 0 ≤ α * |w-y| := by positivity
  change |w-y| * α - |Q| ≤ _ at t1
  linarith

theorem speedImage {f : ℝ → ℝ} {k : NNReal} (lip : LipschitzWith k f) {W : Set ℝ} (mw : MeasurableSet W) :
    volume (f '' W) ≤ ∫⁻ w in W, ENNReal.ofReal |deriv f w| := by
  have := nearSlice lip mw (subset_refl (f '' W)) univ
  rwa [Measure.restrict_apply_univ,Measure.map_apply lip.continuous.measurable MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at this

/-- the chart parameter of the tile representative of an end -/
def endPar (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : Fin 2) (n : Z) (z : EndIndex) : ℝ :=
  ((tilePair u K c z).1+shift n) i

def endDen (u : Plane → Plane) (K : Set Plane) (c : ℝ) (σ : ℝ → Plane) (i : Fin 2) (n : Z) (z : EndIndex) : ℝ :=
  (Y (jacobian u (tilePair u K c z).1)+c)*rayAlpha σ (tauOut u ∘ σ) (endPar u K c i n z)

set_option maxHeartbeats 1000000 in
theorem Inward.speedPiece (h : Inward u K S c γ P P₀ L) (hγ : 0 ≤ γ) (hA : X A ≤ 1) (hp : AffPer A u)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K) (per : AffPer A v)
    {s₀ : Plane} (m₀ : s₀ ∈ S) (g : ArcChart F[u] s₀) {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (ρr : ρ ≤ g.r)
    (tr : ∀ w ∈ ball (s₀ g.i) ρ, ∀ y ∈ ball (s₀ g.i) ρ,
      m*|w-y| ≤ |areaSign 0 (tauOut u (g.σ y)) (g.σ w-g.σ y)|)
    (n k : Z) (i : ℕ) (j : Bool) {W : Set ℝ} (sub : W ⊆ lineS u K c i)
    (good : ∀ w ∈ W, (tilePair u K c (i,w,j)).1+shift n ∈ P ∧
      dist ((tilePair u K c (i,w,j)).1+shift n) s₀ < ρ ∧
      tilt u c (tilePair u K c (i,w,j)).1 (tilePair u K c (i,w,j)).2 ≤ 0)
    (fl : ∀ w ∈ W, endFloor u K c (i,w,j) = k) :
    ∃ (f : ℝ → ℝ) (M : NNReal), LipschitzWith M f ∧ (∀ w ∈ W, f w = endPar u K c g.i n (i,w,j)) ∧
      ∀ᵐ w ∂volume, w ∈ W → 0 < endDen u K c g.σ g.i n (i,w,j) ∧ 0 ≤ edgeM u v K c (i,w,j) ∧
        |deriv f w| = edgeM u v K c (i,w,j)/endDen u K c g.σ g.i n (i,w,j) := by
  have C := h.crv
  have h1 : ContDiff ℝ 1 u := C.hs.of_le (by simp)
  let φ := fun w => endPar u K c g.i n (i,w,j)
  let p := fun w => (tilePair u K c (i,w,j)).1
  have lev (w) (mw : w ∈ W) : X (jacobian u (p w+shift n)) = c := C.lev _ (h.P₀S (h.PP (good w mw).1))
  have back (w) (mw : w ∈ W) : g.σ (φ w) = p w+shift n :=
    g.back _ ((good w mw).2.1.trans_le ρr) ((lev w mw).trans (C.lev _ m₀).symm)
  have inB (w) (mw : w ∈ W) : φ w ∈ ball (s₀ g.i) ρ :=
    mem_ball.mpr ((coordDist _ _ g.i).trans_lt (good w mw).2.1)
  have fact (w) (mw : w ∈ W) := h.endFacts hγ hp (z := (i,w,j)) (sub mw) (good w mw).1 (good w mw).2.2
  obtain ⟨D,hD,rb⟩ := radialBound (K := K) C.hs.continuous hA hp C.hc
  have dl := (axisLip C.hs.continuous hp C.hk hv C.cp eq i).mono sub
  let d := axis u K c i
  let a := fun w => radial u K c (i,w,j)
  let l := lineAt (codeAt i)
  have lift (w) (mw : w ∈ W) : p w+shift k = (endPair u K c (i,w,j)).1 := by
    rw [← fl w mw];exact sub_add_cancel _ _
  have rep (w) (mw : w ∈ W) : p w = l w-shift k+a w • d w := by
    rw [sub_add_eq_add_sub,eq_sub_iff_add_eq]
    exact (lift w mw).trans (endChart hv C.cp eq (sub mw) j).2.1
  have dτ (w) (mw : w ∈ W) : d w = tauOut u (g.σ (φ w)) ∨ d w = -tauOut u (g.σ (φ w)) := by
    have t := (fact w mw).1
    rw [back w mw,tauPer h1 hp]
    rcases tileAxes (K := K) (c := c) hp (i,w,j) with q|q
    · left;exact q.1.symm.trans t
    · right;have := q.1.symm.trans t
      rw [← this,neg_neg]
  -- Lipschitz
  obtain ⟨H,dl'⟩ : ∃ H : NNReal, LipschitzOnWith H d W := ⟨_,dl⟩
  let N : ℝ := (1+D*H)/m
  have hN : 0 ≤ N := by have := H.2;positivity
  have lipφ : LipschitzOnWith N.toNNReal φ W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x mx y my
    rw [Real.coe_toNNReal _ hN,Real.dist_eq,Real.dist_eq]
    have t := tr _ (inB x mx) _ (inB y my)
    have e1 : |areaSign 0 (tauOut u (g.σ (φ y))) (g.σ (φ x)-g.σ (φ y))| =
        |areaSign 0 (d y) (p x-p y)| := by
      rw [back x mx,back y my,add_sub_add_right_eq_sub,← back y my]
      rcases dτ y my with q|q
      · rw [q]
      · rw [q,show -tauOut u (g.σ (φ y)) = (-1:ℝ) • tauOut u (g.σ (φ y)) by simp,areaSmulL]
        simp
    have e2 : p x-p y = (l x-l y)+a x • (d x-d y)+(a x-a y) • d y := by
      rw [rep x mx,rep y my,smul_sub,sub_smul];abel
    have e3 : areaSign 0 (d y) (p x-p y) = areaSign 0 (d y) ((l x-l y)+a x • (d x-d y)) := by
      rw [e2];simp only [areaSign,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul];ring
    have ud : ‖d y‖ = 1 := by
      have q := (C.tauSpec (s := g.σ (φ y)) (by rw [back y my];exact h.P₀S (h.PP (good y my).1))).1
      rcases dτ y my with w|w <;> rw [w]
      · exact q
      · rw [norm_neg];exact q
    have e4 := areaBound (d y) ((l x-l y)+a x • (d x-d y))
    rw [ud,one_mul] at e4
    have e5 : ‖(l x-l y)+a x • (d x-d y)‖ ≤ (1+D*H) * |x-y| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm,(lineIso (codeAt i)).dist_eq,Real.dist_eq]
      have b1 := dl'.dist_le_mul x mx y my
      rw [Real.dist_eq] at b1
      have b2 : |a x| ≤ D := rb i x (sub mx) j
      have b3 := mul_le_mul b2 b1 dist_nonneg hD.le
      linarith
    rw [e1,e3] at t
    have e6 := t.trans (e4.trans e5)
    unfold N
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    linarith
  obtain ⟨f,lf,ef⟩ := lipφ.extend_real
  refine ⟨f,_,lf,fun w mw => (ef mw).symm,?_⟩
  let σ' := fun w => g.σ w-shift n
  have pt (w) (mw : w ∈ W) : σ' (f w) = p w := by
    rw [← ef mw];unfold σ';rw [back w mw,add_sub_cancel_right]
  have dσ (w) (mw : w ∈ W) : DifferentiableAt ℝ g.σ (f w) := by
    rw [← ef mw]
    exact (g.smooth _ (ball_subset_ball ρr (inB w mw))).1.differentiableAt (by simp)
  have sp := nearChartSpeed (σ := σ') (τ := tauOut u ∘ g.σ) h1 hp C.hk hv C.hc eq per sub lf
    (n := k) (fun w mw => by rw [pt w mw];exact lift w mw) pt (fun w mw => (dσ w mw).sub_const _)
  filter_upwards [sp] with w sp mw
  have sp := sp mw
  simp only [pt w mw] at sp
  obtain ⟨t1,t2,_⟩ := fact w mw
  have lp : X (jacobian u (p w)) = c := by rw [← jacPeriodic h1 hp _ n];exact lev w mw
  obtain ⟨r1,r2⟩ := sp lp (by
    rw [Function.comp_apply,← ef mw,back w mw,tauPer h1 hp];exact t1.symm) t2
  have ea : rayAlpha σ' (tauOut u ∘ g.σ) (f w) = rayAlpha g.σ (tauOut u ∘ g.σ) (φ w) := by
    unfold rayAlpha σ'
    rw [deriv_sub_const,← ef mw]
  have pa : 0 < rayAlpha g.σ (tauOut u ∘ g.σ) (φ w) :=
    C.alphaPos m₀ g (ball_subset_ball ρr (inB w mw)) (by rw [back w mw];exact h.P₀S (h.PP (good w mw).1))
  have py : 0 < Y (jacobian u (p w))+c := by linarith [(abs_lt.mp (C.n1 _ lp)).1]
  have pd : 0 < endDen u K c g.σ g.i n (i,w,j) := mul_pos py pa
  refine ⟨pd,r2,?_⟩
  rw [eq_div_iff pd.ne',← r1,ea]
  unfold endDen;ring
#print axioms Curve.chartTransverse
#print axioms Inward.speedPiece
