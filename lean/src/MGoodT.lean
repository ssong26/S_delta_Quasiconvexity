import MGood
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}

theorem cellNorm {p : Plane} (h : p ∈ cell) : ‖p‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  nlinarith [(h 0).1,(h 0).2,(h 1).1,(h 1).2]

set_option maxHeartbeats 2500000 in
/-- what section 8 leaves for a good point, with the closeness chosen after `lam` -/
theorem goodT {k : NNReal} {ξ : ℝ} (hu : LipschitzWith k u) (hs : ContDiff ℝ ∞ u) (ha : X A ≤ 1)
    (hp : AffPer A u) (hc : 1 < c) (hk : allowed u c K)
    (N1 : ∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian u p) - c| < r →
      g ≤ X (jacobian u p) - |Y (jacobian u p)|)
    (N2 : ∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian u p) - c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    (N3 : ∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ unitTile | X (jacobian u p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian u p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian u x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian u x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ))
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c) (hξ : ξ < 1/2) :
    ∃ F > (0:ℝ), ∀ t > (0:ℝ), ∃ lam > (0:ℝ), ∃ κ > (0:ℝ), ∀ g > (0:ℝ), ∀ b > (0:ℝ),
      ∃ β > (0:ℝ), ∃ (B : ℝ → Set Plane) (π : ℝ → Plane → Plane), ∀ᶠ ε in 𝓝[>] (0:ℝ),
        debit u c ε (nearPart u K c ξ ε β ∩ B ε) ≤ t ∧
        (∀ E : Set Plane, MeasurableSet E → ∀ H ⊆ (nearPart u K c ξ ε β \ B ε) ∩ cell,
          MapsTo (π ε) H E → debit u c ε H ≤ F*(curveMeasure8 u c).real E) ∧
        ∀ p ∈ (nearPart u K c ξ ε β \ B ε) ∩ cell, 4*ε < c-X (jacobian u p) ∧ π ε p ∈ slopeSet u c lam ∧
          dist p (π ε p) < b ∧ κ*dist p (π ε p) ≤ c-X (jacobian u p) ∧
          ∀ q ∈ K, slack u c p q < ε*dist p q → tilt u c p q < g := by
  obtain ⟨r,hr,m,hm,C,hC,Λ,hΛ,η,C₀,F,hF,out⟩ := normalEight hu hs ha hp hc N1 N2 N3
  obtain ⟨g₁,hg₁,r₁,h₁,n₁⟩ := N1
  obtain ⟨m₂,hm₂,r₂,h₂,n₂⟩ := N2
  have n1 (x) (l : X (jacobian u x) = c) : |Y (jacobian u x)| < c := by
    have := n₁ x (by rw [l,sub_self,abs_zero];exact h₁);linarith
  have n2 (x) (l : X (jacobian u x) = c) : 0 < ‖fderiv ℝ F[u] x‖ :=
    hm₂.trans_le (n₂ x (by rw [l,sub_self,abs_zero];exact h₂))
  have cF : Continuous F[u] := Xc.comp (jacSmooth (hs.of_le (by simp) : ContDiff ℝ 1 u))
  let r₃ := min r₁ r₂
  have h₃ : 0 < r₃ := by positivity
  have smooth (z) (l : |F[u] z-c| < r₃) : DifferentiableAt ℝ F[u] z ∧ m₂ ≤ ‖fderiv ℝ F[u] z‖ := by
    have g := n₁ z (l.trans_le (min_le_left _ _))
    exact ⟨(levelSmoothTwo hs (by linarith)).differentiableAt (by simp),n₂ z (l.trans_le (min_le_right _ _))⟩
  refine ⟨F,hF,fun t ht => ?_⟩
  obtain ⟨lam,l,hl⟩ := ((out t ht).and self_mem_nhdsWithin).exists
  have hl : 0 < lam := hl
  let κ := min (m₂/2) (9/10*(m*lam))
  have hκ : 0 < κ := by positivity
  refine ⟨lam,hl,κ,hκ,fun g hg b hb => ?_⟩
  obtain ⟨γ,l,hγ⟩ := (l.and (Ioo_mem_nhdsGT hg)).exists
  obtain ⟨β,⟨δ,hδ,e⟩,hβ⟩ := (l.and (Ioo_mem_nhdsGT (show 0 < min r₃ (κ*min b 1) by positivity))).exists
  have key (ε : ℝ) : ∃ B : Set Plane, ∃ π : Plane → Plane, ε ∈ Ioo 0 δ →
        debit u c ε (nearPart u K c ξ ε β ∩ B) ≤ t ∧
        (∀ E : Set Plane, MeasurableSet E → ∀ H ⊆ (nearPart u K c ξ ε β \ B) ∩ cell,
          MapsTo π H E → debit u c ε H ≤ F*(curveMeasure8 u c).real E) ∧
        ∀ p ∈ (nearPart u K c ξ ε β \ B) ∩ cell, 4*ε < c-X (jacobian u p) ∧ π p ∈ slopeSet u c lam ∧
          dist p (π p) < b ∧ κ*dist p (π p) ≤ c-X (jacobian u p) ∧
          ∀ q ∈ K, slack u c p q < ε*dist p q → tilt u c p q < g := by
    by_cases he : ε ∈ Ioo 0 δ
    · obtain ⟨π,side,axis,a,q,v⟩ := (e c ⟨by linarith,by linarith⟩ K hk reg ε he).2
      refine ⟨_,π,fun _ => ⟨a ξ hξ,q ξ hξ,fun p j => ?_⟩⟩
      obtain ⟨lev,gp,thin,thick⟩ := v ξ hξ p j
      have nb := j.1.2
      simp only [bad8,mem_union,not_or] at nb
      have pK : p ∈ K := j.1.1.1.1
      have gβ : c-X (jacobian u p) < β := by
        have := j.1.1.2
        simp only [farZone,mem_ofPred_eq,not_le] at this
        linarith
      have hlow : lam < alpha8 u (π p) := not_le.mp nb.1.2
      have dk : κ*dist p (π p) ≤ c-X (jacobian u p) := by
        by_cases th : p ∈ thin8 u c ε C₀
        · rw [thin th]
          have := (distance8 cF hm₂ smooth (reg p pK) (gβ.trans (hβ.2.trans_le (min_le_left _ _)))).2.1
          rw [le_div_iff₀ hm₂] at this
          have k1 : κ ≤ m₂/2 := min_le_left _ _
          have := mul_le_mul_of_nonneg_right k1 (dist_nonneg (x := p) (y := closest8 F[u] c p))
          change κ*dist p (closest8 F[u] c p) ≤ _
          linarith
        · obtain ⟨_,_,_,_,_,_,_,z1,_,z2,_⟩ := thick th
          have z2 := (abs_le.mp z2).1
          unfold gap8 at z2
          have k1 : κ ≤ 9/10*(m*lam) := min_le_right _ _
          have k2 : m*lam ≤ psi8 u (π p) := (mul_le_mul_of_nonneg_left hlow.le hm.le).trans z1
          have := mul_le_mul_of_nonneg_right (k1.trans (mul_le_mul_of_nonneg_left k2 (by norm_num))) (dist_nonneg (x := p) (y := π p))
          linarith
      have ds : dist p (π p) < min b 1 := by
        have := (dk.trans_lt gβ).trans (hβ.2.trans_le (min_le_right _ _))
        exact lt_of_mul_lt_mul_left this hκ.le
      refine ⟨gp,slopeMem hs n1 n2 ?_ lev hlow,ds.trans_le (min_le_left _ _),dk,fun y my sl => ?_⟩
      · have := cellNorm j.2
        have w := ds.trans_le (min_le_right _ _)
        rw [dist_comm,dist_eq_norm] at w
        have := norm_le_norm_add_norm_sub' (π p) p
        linarith
      · by_contra! w
        refine nb.1.1.1 ⟨y,⟨⟨⟨⟨pK,fun z => ?_⟩,j.1.1.2⟩,j.2⟩,my,sl⟩,hγ.2.le.trans w⟩
        have := z.2 y my
        unfold slack at sl
        linarith
    · exact ⟨∅,id,fun h => (he h).elim⟩
  choose B π q using key
  exact ⟨β,hβ.1,B,π,by filter_upwards [Ioo_mem_nhdsGT hδ] with ε he using q ε he⟩
#print axioms goodT
