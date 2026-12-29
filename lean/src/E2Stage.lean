import E2Total
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 4800000 in
theorem E2proof {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    {A₀ : Mat} (hs : ContDiff ℝ ∞ u) (ha : X A₀ ≤ 1) (hp : AffPer A₀ u)
    {a B m g₀ r₀ : ℝ} (ha₁ : 1 < a) (hab : a ≤ B) (hm : 0 < m)
    (hg : 0 < g₀) (hr₀ : 0 < r₀)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r₀ →
      g₀ ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r₀ →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    (ρ : ℝ → Measure Plane) [∀ c, IsFiniteMeasure (ρ c)]
    (len : ∀ c ∈ Icc a B, ρ c = (μH[1] : Measure Plane).restrict (band8 u c)) :
    let f := fun x => X (jacobian u x)
    let near := closest8 f
    let α := alpha8 u
    ∀ᶠ C : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
    ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ D > (0:ℝ), ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ᶠ β in 𝓝[>] (0:ℝ),
    ∃ δ > (0:ℝ), ∀ c ∈ Icc a B, ∀ K, allowed u c K →
    (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε ∈ Ioo (0:ℝ) δ,
    ∀ (π : Plane → Plane) (side : Plane → Bool) (axis : Plane → Plane)
      (P : ℕ → ℕ → Set (Plane × Plane)) (I : ℕ → Finset Plane),
      let U := drop8 u c ε β K
      let A := high8 u c ε β γ K
      let Z := thin8 u c ε C₀
      let T := tang8 u c ε β γ Λ K α (near c)
      let w := mass8 P π side
      let ρ := ρ c
      (∀ i, (↑(I i) : Set Plane).PairwiseDisjoint (fun e => closedBall e (η*Real.sqrt (dy8 i)/2))) →
      (∀ i j, IsSigmaCompact (P i j)) →
      (∀ i j o, IsSigmaCompact {s | (i,j) ∈ hits8 P π side o s}) →
      (∀ p ∈ (U \ (A ∪ T)) \ Z, ∃ i j q, (p,q) ∈ P i j) →
      (∀ i j, ∀ z ∈ P i j, let p := z.1; let s := π p
        z ∈ class8 u c ε β γ C₀ Λ K (alpha8 u) (near c) i j ∧
        axis p ∈ I i ∧ ‖axis p‖ = 1 ∧ dist (axis p) (rayDir p z.2) ≤ η*Real.sqrt (dy8 i) ∧
        projection8 (axis p) (side p) p s ∧ s ∈ band8 u c ∧
        m*alpha8 u s ≤ psi8 u s ∧ psi8 u s ≤ C*alpha8 u s ∧
        |gap8 u c p-psi8 u s*dist p s| ≤ psi8 u s*dist p s/10 ∧
        dist p s ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p s ≤ C*alpha8 u s/Λ^2 ∧
        Λ*Real.sqrt (dy8 i)/2 ≤ alpha8 u s) →
      (∀ o, Integrable (w o) ρ) →
      (∀ o p, Summable (fun ij : hits8 P π side o p => dy8 ij.val.2/dy8 ij.val.1)) →
      (∀ E : Set Plane, MeasurableSet E → ∀ H ⊆ (U \ (A ∪ T)) \ Z,
            MapsTo π H E → debit u c ε H ≤ D * ∫ s in E, w true s + w false s ∂ρ) ∧
          (∀ i j o, ∀ E : Set Plane, MeasurableSet E → ∀ H : Set Plane,
            (∀ p ∈ H, π p ∈ E ∧ side p = o ∧ ∃ q, (p,q) ∈ P i j) →
            debit u c ε H ≤ D * ∫ s in E,
              {s | (i,j) ∈ hits8 P π side o s}.indicator
                (fun s => dy8 j/dy8 i*(α s+dy8 j/dy8 i)) s ∂ρ) := by
  intro f near α
  have bp : 0 < B := by linarith
  have hf : Continuous f := Xc.comp (jacSmooth (hs.of_le (by simp)))
  let T₀ := closedBall (0 : Plane) 3 ∩ f ⁻¹' Icc a B
  have k₀ : IsCompact T₀ := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hf)
  have gap (c) (hc : c ∈ Icc a B) (p) (h : f p = c) :=
    N1 c hc p (by change |f p-c| < r₀;rw [h];simpa using hr₀)
  have smooth : ∀ p ∈ T₀, ContDiffAt ℝ 2 f p := fun p h =>
    levelSmoothTwo hs (by have j := gap _ h.2 p rfl;unfold f at j;linarith)
  obtain ⟨d,hd,K₀,hK,quad⟩ := quadraticError k₀ smooth
  obtain ⟨M,hM,bd⟩ := globalBend hs hp
  have lipF : LipschitzWith ⟨M,hM.le⟩ (fderiv ℝ u) :=
    lipschitzWith_of_nnNorm_fderiv_le ((contDiff_infty_iff_fderiv.mp hs).2.differentiable (by simp))
      (fun x => bd x)
  obtain ⟨L,hL,lip⟩ := alphaLip8 hs ha₁ hm hg hr₀ N1 N2
  filter_upwards [firstFive8 hs ha hp ha₁ hg hr₀ N1,eventually_gt_atTop (0:ℝ)] with C g cp
  filter_upwards [g,eventually_gt_atTop (0:ℝ)] with R y rp
  filter_upwards [y,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with η h eq
  have ep := eq.1
  let W := C+1+12/g₀*M
  obtain ⟨N,count⟩ := coneCount8 W ep
  let D₀ := 16*R*(1+4/(m*η))
  have dp : 0 < D₀ := by unfold D₀;positivity
  let D := 4*B*D₀*((N+1:ℕ):ℝ)
  have pd : 0 < D := by unfold D;positivity
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (Real.sqrt (2*K₀*C/m))] with Λ cl wide
  have lp := cp.trans_le cl
  have big : 2*K₀*C ≤ m*Λ^2 := by
    rw [mul_comm m]
    exact (div_le_iff₀ hm).mp (Real.sqrt_le_iff.mp wide).2
  intro C₀ h₀
  refine ⟨D*2,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (d^2/2) 1 by positivity)] with γ l
  filter_upwards [Ioo_mem_nhdsGT hr₀] with β lb
  obtain ⟨small,one⟩ := lt_min_iff.mp l.2
  obtain ⟨δ,hδ,t⟩ := h C₀ h₀ γ β one.le lb.2
  refine ⟨min δ 1,by positivity,?_⟩
  intro c hc K hk reg ε he π side axis P I U A Z T w ν dis ps hits cov sel int sm
  have ec : ε < c := by linarith [hc.1,(lt_min_iff.mp he.2).2]
  have pc : 0 < c := by linarith [hc.1]
  have ee := he.1
  obtain ⟨_,turn,_,_,exit⟩ := t c hc K hk reg ε ⟨ee,(lt_min_iff.mp he.2).1⟩
  have ac : ContinuousOn α (band8 u c) := by
    have y : LipschitzOnWith ⟨L,hL⟩ α (band8 u c) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x i y j
      rw [Real.dist_eq,abs_le]
      have v := lip c hc y j x i
      rw [dist_comm] at v
      change -(L*dist x y) ≤ alpha8 u x-alpha8 u y ∧ _ ≤ L*dist x y
      try unfold α
      constructor <;> linarith [lip c hc x i y j]
    exact y.continuousOn
  have n₁ (p) (b : X (jacobian u p) = c) : |Y (jacobian u p)| < c := by linarith [gap c hc p b]
  have n₂ (p) (b : X (jacobian u p) = c) : m ≤ ‖fderiv ℝ f p‖ :=
    N2 c hc p (by rw [b];simpa using hr₀)
  have cost : ∀ i j o, ∀ E : Set Plane, MeasurableSet E → ∀ H : Set Plane,
      (∀ p ∈ H, π p ∈ E ∧ side p = o ∧ ∃ q, (p,q) ∈ P i j) →
      debit u c ε H ≤ D * ∫ s in E, {s | (i,j) ∈ hits8 P π side o s}.indicator
        (fun s => dy8 j/dy8 i*(α s+dy8 j/dy8 i)) s ∂ν := by
    intro i j o E me H l
    let Y₀ := {s | (i,j) ∈ hits8 P π side o s}
    have my : MeasurableSet Y₀ := by
      obtain ⟨F,k,e⟩ := hits i j o
      unfold Y₀
      rw [← e]
      exact MeasurableSet.iUnion (fun n => (k n).measurableSet)
    have gp : 0 < dy8 i := by unfold dy8;positivity
    have b₀ : 0 < dy8 j := by unfold dy8;positivity
    have sub : H ⊆ cell := by
      intro p a
      obtain ⟨q,m⟩ := (l p a).2.2
      exact (sel i j (p,q) m).1.1.1.2
    have b (p) (a : p ∈ H) : X (jacobian u p) ≤ c ∧ gap8 u c p ≤ dy8 j := by
      obtain ⟨q,m⟩ := (l p a).2.2
      have w := (sel i j (p,q) m).1
      exact ⟨reg p w.1.1.1.1.1,w.2.2.2.2.1.2⟩
    apply classPrice8 hu hs pc hc.2 ee b₀ gp dp (len c hc) ac me my sub b
    have mc : MeasurableSet (band8 u c) := (isClosed_closedBall.inter
      (isClosed_eq hf (continuous_const (y := c)))).measurableSet
    apply classArea8 hs n₁ (fun p h => hm.trans_le (n₂ p h)) hk.1
      ((my.inter me).inter mc) inter_subset_right ac hm ep gp b₀ rp ee
      (I := I i) (W := W*Real.sqrt (dy8 i))
    · intro p J a h
      exact (count pc n₁ _ (by positivity) J (fun e j => (h e j).1)
        (fun _ i _ j => dis _ (a i) (a j)) p (fun e j => (h e j).2)).trans (Nat.le_succ _)
    intro p ph
    obtain ⟨x,u₁,q,mq⟩ := l p ph
    obtain ⟨h₁,mem,unit,ev,line,lev,sc,up,err,dr,da,al⟩ := sel i j (p,q) mq
    have y : π p ∈ Y₀ := ⟨(p,q),mq,rfl,u₁⟩
    obtain ⟨pair₀,out,lt,bin,bin',_⟩ := h₁
    have l₀ := bin.1
    unfold dy8 at l₀
    rw [pow_succ] at l₀
    have rd : Real.sqrt (dy8 i) < d := by
      rw [Real.sqrt_lt gp.le hd.le]
      unfold dy8;linarith
    have ds : dist p (π p) ≤ Real.sqrt (dy8 i) :=
      dr.trans ((div_le_iff₀ lp).mpr (by rw [mul_comm (Real.sqrt _)];gcongr))
    have lv : X (jacobian u (π p)) = c := lev.2
    have st : π p ∈ T₀ := ⟨lev.1,show f (π p) ∈ Icc a B by change X _ ∈ _;rw [lv];exact hc⟩
    have ap : 0 < alpha8 u (π p) := lt_of_lt_of_le (by positivity) al
    have pp : 0 < gap8 u c p := lt_of_lt_of_le (by unfold dy8;positivity) bin'.1.le
    have det := chartNormal8 hm hK.le lp big line lv pp sc err da (n₂ _ lv)
      (quad _ st _ (ds.trans_lt rd))
    have z := show (p,q) ∈ {z ∈ pairs8 u c ε β K | tilt u c z.1 z.2 < γ ∧ z.1 ∉ Z}
      from ⟨pair₀,lt,out⟩
    obtain ⟨v,w,hv,hw,sat,dv⟩ := turn (p,q) z
    have close : dist (axis p) v ≤ (C+1)*Real.sqrt (dy8 i) := by
      have r := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt bin.2) cp.le
      have u₂ := mul_le_mul_of_nonneg_right eq.2.le (Real.sqrt_nonneg (dy8 i))
      dsimp only at dv ev r
      linarith [dist_triangle_right (axis p) v (rayDir p q),
        dist_nonneg (x := w) (y := rayDir (u p) (u q))]
    have cone := coneMember8 hs hg hM.le lev (gap c hc _ lv) hv hw sat close ds (lipF.dist_le_mul _ _)
    refine ⟨axis p,mem,unit,π p,⟨⟨y,x⟩,lev⟩,cone,ap,det,
      if side p then dist p (π p) else -dist p (π p),line,?_,pair₀.1.1.1.1,
      (exit (p,q) z i bin (axis p) unit ev).2⟩
    have ll : dist p (π p) ≤ 2*dy8 j/(m*alpha8 u (π p)) := by
      rw [le_div_iff₀ (by positivity)]
      have ma := mul_le_mul_of_nonneg_right sc (dist_nonneg (x := p) (y := π p))
      dsimp only at ma err
      linarith [(abs_le.mp err).1,(b p ph).2]
    split <;> simpa [abs_of_nonneg dist_nonneg] using ll
  constructor
  · intro E me H sub maps
    exact totalClass8 hu ee pd.le hk.1 reg me (fun _ j => (sub j).1.1.1.1.1) maps
      (fun p j => cov p (sub j)) hits (fun i j z m => ratioLe8 ec (sel i j z m).1)
      int sm (fun i j o => cost i j o E me)
  · intro i j o E me H l
    have z := cost i j o E me ∅ (by simp)
    simp only [debit,setIntegral_empty,zero_div] at z
    exact (cost i j o E me H l).trans
      (mul_le_mul_of_nonneg_right (by linarith) (nonneg_of_mul_nonneg_right z pd))
#print axioms E2proof
