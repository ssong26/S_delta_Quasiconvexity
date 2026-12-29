import MNice
import MFirst
import MPiece
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

set_option maxHeartbeats 1000000 in
/-- loss near a compact piece of the curve is paid by the gain along that piece -/
theorem Inward.localLoss (h : Inward u K S c γ P P₀ L) {κ a ξ : ℝ} (hκ : 0 < κ) (ha : 0 < a) (R : ℝ)
    (hx : 0 < ξ) {s₀ : Plane} (m₀ : s₀ ∈ S) (g : ArcChart F[u] s₀) :
    ∃ r > (0:ℝ), ∀ q : Piece u S P, q.s₀ = s₀ → HEq q.g g → (∀ x ∈ q.E, dist x s₀ < r) →
      ∀ t > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ I : Set Plane, IntegrableOn (lossG u c) I ∧
        (∀ s ∈ q.E, ∀ p y, (s,p,y) ∈ thickPairs u K P c γ a R → pairError u c (s,p,y) < b →
          0 < c-X (jacobian u p) → κ*dist p s ≤ c-X (jacobian u p) →
          slack u c p y ≤ (1/2+ξ)*ε*dist p y → p ∈ I) ∧
        (∫ x in I, lossG u c x)/ε ≤ (1/2+ξ)*(∫ w in q.T, q.gain u c L w)+t := by
  have C := h.crv
  have PS := h.PP.trans h.P₀S
  obtain ⟨r₁,hr₁,m,hm,M₁,hM₁,S₁,kS₁,rg,lev₁,nice⟩ := C.nice m₀ g
  obtain ⟨ρ₁,hρ₁,first⟩ := h.first hκ ha R m₀ g
  obtain ⟨M₂,bL⟩ := (h.k₀.image_of_continuousOn h.cL).isBounded.exists_norm_le
  have bL (s) (ms : s ∈ P) : |L s| ≤ M₂ := bL _ ⟨s,h.PP ms,rfl⟩
  let M := max M₁ M₂
  have hM : 0 < M := lt_max_of_lt_left hM₁
  classical
  let σ := (ball (s₀ g.i) r₁).piecewise g.σ (fun _ => s₀)
  let τ := tauOut u ∘ σ
  have loc {w} (mw : w ∈ ball (s₀ g.i) r₁) : σ =ᶠ[𝓝 w] g.σ := by
    filter_upwards [isOpen_ball.mem_nhds mw] with y my using piecewise_eq_of_mem _ _ _ my
  have locτ {w} (mw : w ∈ ball (s₀ g.i) r₁) : τ =ᶠ[𝓝 w] tauOut u ∘ g.σ :=
    (loc mw).fun_comp (tauOut u)
  have eα {w} (mw : w ∈ ball (s₀ g.i) r₁) : rayAlpha σ τ w = rayAlpha g.σ (tauOut u ∘ g.σ) w := by
    unfold rayAlpha;rw [(loc mw).deriv_eq,(locτ mw).eq_of_nhds]
  have eσ {w} (mw : w ∈ ball (s₀ g.i) r₁) : σ w = g.σ w := (loc mw).eq_of_nhds
  have mψ : Measurable (rayPsi u σ τ) := by
    have : rayPsi u σ τ = (ball (s₀ g.i) r₁).piecewise (fun w => psiOut u (g.σ w)) (fun _ => psiOut u s₀) := by
      funext w
      change psiOut u (σ w) = _
      by_cases mw : w ∈ ball (s₀ g.i) r₁
      · rw [piecewise_eq_of_mem _ _ _ mw,eσ mw]
      · rw [piecewise_eq_of_notMem _ _ _ mw];unfold σ;rw [piecewise_eq_of_notMem _ _ _ mw]
    rw [this]
    refine ContinuousOn.measurable_piecewise (fun w mw => ?_) continuousOn_const measurableSet_ball
    obtain ⟨_,b,_,_,e,_⟩ := nice w mw
    exact (ContinuousAt.comp (g := psiOut u) (f := g.σ) e b.continuousAt).continuousWithinAt
  have w₀ : s₀ g.i ∈ ball (s₀ g.i) r₁ := mem_ball_self hr₁
  have n₀ := nice _ w₀
  obtain ⟨δ,hδ,plane⟩ := nearDPlane (ξ := ξ) (M := M) (m := m) (w₀ := s₀ g.i) C.hs kS₁
    (fun s j => (lev₁ s j).1) (fun s j => (lev₁ s j).2)
    hm hM hx.le (σ := σ) (τ := τ) ((n₀.2.1.of_le (by norm_num)).congr_of_eventuallyEq (loc w₀))
    (n₀.2.2.2.1.congr_of_eventuallyEq (locτ w₀)) (by rw [eα w₀];exact hm.trans_le n₀.2.2.2.2.2.2.1) mψ
  let r₂ := min r₁ δ
  have hr₂ : 0 < r₂ := by positivity
  refine ⟨min ρ₁ r₂,by positivity,?_⟩
  intro q e₁ e₂ close t ht
  obtain ⟨s₁,m₁,g₁,ρ,m',hρ,hm',ρr,tr,n,E,kE,EP,Eb,tile⟩ := q
  dsimp only at e₁ e₂ close
  subst e₁
  have e₂ := eq_of_heq e₂
  subst e₂
  set q : Piece u S P := ⟨s₁,m₁,g₁,ρ,m',hρ,hm',ρr,tr,n,E,kE,EP,Eb,tile⟩
  have kT := q.kT
  have Tb : q.T ⊆ ball (s₁ g₁.i) r₂ := by
    rintro _ ⟨x,mx,rfl⟩
    exact mem_ball.mpr ((coordDist _ _ g₁.i).trans_lt ((close x mx).trans_le (min_le_right _ _)))
  have eT {w} (mw : w ∈ q.T) : g₁.σ w ∈ E := (q.onT C PS mw).1
  -- thickening
  let f := fun w => (Y (jacobian u (g₁.σ w))+c)*rayAlpha g₁.σ (tauOut u ∘ g₁.σ) w
  let B := (1/2+ξ)*(M*M₁)
  have hB : 0 < B := by positivity
  obtain ⟨θ₁,hθ₁,sub₁⟩ := kT.exists_cthickening_subset_open isOpen_ball Tb
  have vT : volume q.T ≠ (⊤ : ℝ≥0∞) := kT.measure_ne_top
  have ev := (tendsto_measure_cthickening_of_isCompact (μ := volume) kT).eventually
    (gt_mem_nhds (ENNReal.lt_add_right vT (ENNReal.ofReal_pos.mpr (show 0 < t/(2*B) by positivity)).ne'))
  obtain ⟨θ₂,hθ₂,sub₂⟩ := Metric.mem_nhds_iff.mp ev
  let θ := min θ₁ (θ₂/2)
  have hθ : 0 < θ := by positivity
  let W := cthickening θ q.T
  have kW : IsCompact W := kT.cthickening
  have TW : q.T ⊆ W := self_subset_cthickening _
  have Wb : W ⊆ ball (s₁ g₁.i) r₂ := (cthickening_mono (min_le_left _ _) _).trans sub₁
  have Wb₁ : W ⊆ ball (s₁ g₁.i) r₁ := Wb.trans (ball_subset_ball (min_le_left _ _))
  have vol : volume.real (W \ q.T) ≤ t/(2*B) := by
    have a : volume W < volume q.T+ENNReal.ofReal (t/(2*B)) := sub₂ (by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hθ]
      exact (min_le_right _ _).trans_lt (half_lt_self hθ₂))
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [measure_sdiff TW kT.measurableSet.nullMeasurableSet vT]
    exact tsub_le_iff_left.mpr a.le
  let l := q.T.piecewise (fun w => L (g₁.σ w)) (fun _ => M)
  have cσ : ContinuousOn g₁.σ W := fun w mw => (nice w (Wb₁ mw)).2.1.continuousAt.continuousWithinAt
  have cL : ContinuousOn (fun w => L (g₁.σ w)) q.T :=
    (h.cL.mono h.PP).comp (cσ.mono TW) (fun w mw => EP (eT mw))
  have ml : Measurable l := cL.measurable_piecewise continuousOn_const kT.measurableSet
  have nn (s) (ms : s ∈ P) : 0 ≤ L s := by
    obtain ⟨_,_,_,_,_,_,z⟩ := h.far s (h.PP ms);rw [← z];exact dist_nonneg
  have lI (w) : l w ∈ Icc 0 M := by
    by_cases mw : w ∈ q.T
    · have : l w = L (g₁.σ w) := piecewise_eq_of_mem _ _ _ mw
      rw [this]
      exact ⟨nn _ (EP (eT mw)),(le_abs_self _).trans ((bL _ (EP (eT mw))).trans (le_max_right _ _))⟩
    · have : l w = M := piecewise_eq_of_notMem _ _ _ mw
      rw [this];exact ⟨hM.le,le_rfl⟩
  have cf : ContinuousOn f W := by
    refine ContinuousOn.mul ?_ fun w mw => (nice w (Wb₁ mw)).2.2.2.2.2.2.2.1.continuousWithinAt
    exact ((Yc.comp (jacSmooth (C.hs.of_le (by simp) : ContDiff ℝ 1 u))).comp_continuousOn cσ).add continuousOn_const
  have iF : IntegrableOn f W := cf.integrableOn_compact kW
  have iG : IntegrableOn (fun w => l w*f w) W := by
    refine Integrable.bdd_mul (c := M) iF ml.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (lI w).1];exact (lI w).2
  have ef {w} (mw : w ∈ W) : (Y (jacobian u (σ w))+c)*rayAlpha σ τ w = f w := by
    rw [eσ (Wb₁ mw),eα (Wb₁ mw)]
  have eg {w} (mw : w ∈ W) : l w*(Y (jacobian u (σ w))+c)*rayAlpha σ τ w = l w*f w := by
    rw [mul_assoc,ef mw]
  have pl := plane l ml W (Wb.trans (ball_subset_ball (min_le_right _ _))) kW.measurableSet (by
      intro w mw
      obtain ⟨a,b,c',d,_,e,i,_,j,_⟩ := nice w (Wb₁ mw)
      refine ⟨by rw [eσ (Wb₁ mw)];exact a,?_,?_,?_,?_,by rw [eα (Wb₁ mw)];exact i,?_,lI w⟩
      · change ‖tauOut u (σ w)‖ = 1;rw [eσ (Wb₁ mw)];exact c'
      · exact (loc (Wb₁ mw)).differentiableAt_iff.mpr (b.differentiableAt (by simp))
      · exact (locτ (Wb₁ mw)).differentiableAt_iff.mpr (d.differentiableAt (by simp))
      · change m ≤ psiOut u (σ w);rw [eσ (Wb₁ mw)];exact e
      · rw [(locτ (Wb₁ mw)).deriv_eq,(locτ (Wb₁ mw)).eq_of_nhds];exact j.trans (le_max_left _ _))
    (iG.congr_fun (fun w mw => (eg mw).symm) kW.measurableSet)
    (iF.congr_fun (fun w mw => (ef mw).symm) kW.measurableSet) (t/2) (by positivity)
  obtain ⟨η,pl,hη⟩ := (pl.and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  obtain ⟨ν,hν,uc⟩ := Metric.uniformContinuousOn_iff.mp (kT.uniformContinuousOn_of_continuous cL) (η/2) (by positivity)
  let η' := min (η/2) (min ν θ)
  have hη' : 0 < η' := by positivity
  obtain ⟨b,hb,first⟩ := first η' hη'
  refine ⟨b,hb,?_⟩
  filter_upwards [pl] with ε pl
  obtain ⟨I,iI,_,cov,bd⟩ := pl
  refine ⟨I,iI,?_,?_⟩
  · intro s ms p y tp pe gp kg sl
    obtain ⟨w,r,dw,hr,_,ep,ps,dl⟩ := first s p y tp ((close s ms).le.trans (min_le_left _ _)) pe gp kg
    have sT : s g₁.i ∈ q.T := ⟨s,ms,rfl⟩
    have wW : w ∈ W := mem_cthickening_of_dist_le w _ _ _ sT (dw.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have slp : 0 ≤ slack u c p y := by
      have := C.hk.2.2.dist_le_mul p tp.2.1.1 y tp.2.2.1.1
      rw [Real.coe_toNNReal _ C.cp.le] at this
      unfold slack;linarith
    have := cov w wW r hr (slack u c p y) (dist p y) ?_ ?_ sl
    · rw [ep,← eσ (Wb₁ wW)];exact this
    · have e1 : η' ≤ η/2 := min_le_left _ _
      by_cases mw : w ∈ q.T
      · have := uc _ mw _ sT (dw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        rw [Real.dist_eq] at this
        have z := (abs_lt.mp this).1
        have bk : g₁.σ (s g₁.i) = s := q.back C PS ms
        dsimp only at z
        rw [bk] at z
        have : l w = L (g₁.σ w) := piecewise_eq_of_mem _ _ _ mw
        rw [this];linarith
      · have : l w = M := piecewise_eq_of_notMem _ _ _ mw
        rw [this]
        have := (le_abs_self _).trans ((bL s (EP ms)).trans (le_max_right M₁ M₂))
        change L s ≤ M at this
        linarith
    · change psiOut u (σ w)*r^2/2 ≤ _
      rw [eσ (Wb₁ wW)]
      refine ps.trans (mul_le_mul_of_nonneg_right ?_ slp)
      have e1 : η' ≤ η/2 := min_le_left _ _
      linarith
  · refine bd.trans ?_
    rw [setIntegral_congr_fun kW.measurableSet (fun w mw => eg mw),
      ← integral_inter_add_sdiff kT.measurableSet iG,inter_eq_right.mpr TW]
    have e1 : ∫ w in q.T, l w*f w = ∫ w in q.T, q.gain u c L w := by
      refine setIntegral_congr_fun kT.measurableSet fun w mw => ?_
      have : l w = L (g₁.σ w) := piecewise_eq_of_mem _ _ _ mw
      change l w*_ = _
      rw [this];unfold f Piece.gain;ring
    have e2 : ∫ w in W \ q.T, l w*f w ≤ M*M₁*(t/(2*B)) := by
      have fin : volume (W \ q.T) < (⊤ : ℝ≥0∞) := (measure_mono sdiff_subset).trans_lt kW.measure_lt_top
      have := norm_setIntegral_le_of_norm_le_const (f := fun w => l w*f w) (C := M*M₁) fin (fun w mw => by
        obtain ⟨a,_,_,_,_,_,i,_,_,j⟩ := nice w (Wb₁ mw.1)
        have y := (abs_lt.mp (lev₁ _ a).2).1
        have z : 0 ≤ f w := mul_nonneg (by linarith) (hm.le.trans i)
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (lI w).1 z)]
        exact mul_le_mul (lI w).2 j z hM.le)
      exact ((le_abs_self _).trans this).trans (mul_le_mul_of_nonneg_left vol (by positivity))
    rw [e1]
    have e3 : (1/2+ξ)*(M*M₁*(t/(2*B))) = t/2 := by unfold B;field_simp
    have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 1/2+ξ by positivity)
    linarith
#print axioms Inward.localLoss
