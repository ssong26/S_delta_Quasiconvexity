import MGoodT
import FReduction
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}

/-- a ball radius and a chart around every point of the curve -/
theorem Inward.charts {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ} (h : Inward u K S c γ P P₀ L)
    {κ a ξ : ℝ} (hκ : 0 < κ) (ha : 0 < a) (R : ℝ) (hx : 0 < ξ) :
    ∃ rad : Plane → ℝ, (∀ s ∈ P, 0 < rad s) ∧ ∀ s ∈ P, ∀ (n : Z) (E : Set Plane), IsCompact E → E ⊆ P →
      (∀ x ∈ E, dist x s < rad s) → (∀ x ∈ E, x-shift n ∈ unitTile) →
      ∃ q : Piece u S P, q.n = n ∧ q.E = E ∧
      ∀ t > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ I : Set Plane, IntegrableOn (lossG u c) I ∧
        (∀ s ∈ E, ∀ p y, (s,p,y) ∈ thickPairs u K P c γ a R → pairError u c (s,p,y) < b →
          0 < c-X (jacobian u p) → κ*dist p s ≤ c-X (jacobian u p) →
          slack u c p y ≤ (1/2+ξ)*ε*dist p y → p ∈ I) ∧
        (∫ x in I, lossG u c x)/ε ≤ (1/2+ξ)*(∫ w in q.T, q.gain u c L w)+t := by
  have C := h.crv
  have PS := h.PP.trans h.P₀S
  have one (s : Plane) : ∃ r : ℝ, s ∈ P → 0 < r ∧ ∀ (n : Z) (E : Set Plane), IsCompact E → E ⊆ P →
      (∀ x ∈ E, dist x s < r) → (∀ x ∈ E, x-shift n ∈ unitTile) →
      ∃ q : Piece u S P, q.n = n ∧ q.E = E ∧
      ∀ t > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ I : Set Plane, IntegrableOn (lossG u c) I ∧
        (∀ s ∈ E, ∀ p y, (s,p,y) ∈ thickPairs u K P c γ a R → pairError u c (s,p,y) < b →
          0 < c-X (jacobian u p) → κ*dist p s ≤ c-X (jacobian u p) →
          slack u c p y ≤ (1/2+ξ)*ε*dist p y → p ∈ I) ∧
        (∫ x in I, lossG u c x)/ε ≤ (1/2+ξ)*(∫ w in q.T, q.gain u c L w)+t := by
    by_cases ms : s ∈ P
    · have m₀ := PS ms
      obtain ⟨g⟩ := arcChart (C.sm s m₀) (C.n2 s (C.lev s m₀))
      obtain ⟨ρ,hρ,m,hm,ρr,tr⟩ := C.chartTransverse m₀ g
      obtain ⟨r,hr,loc⟩ := h.localLoss hκ ha R hx m₀ g
      refine ⟨min ρ r,fun _ => ⟨by positivity,fun n E kE EP Eb tile => ?_⟩⟩
      let q : Piece u S P := ⟨s,m₀,g,ρ,m,hρ,hm,ρr,tr,n,E,kE,EP,fun x j => (Eb x j).trans_le (min_le_left _ _),tile⟩
      exact ⟨q,rfl,rfl,loc q rfl HEq.rfl (fun x j => (Eb x j).trans_le (min_le_right _ _))⟩
    · exact ⟨0,fun j => (ms j).elim⟩
  choose rad hr using one
  exact ⟨rad,fun s m => (hr s m).1,fun s m => (hr s m).2⟩

theorem shiftNeg (n : Z) : shift (-n) = -shift n := by ext i;simp [shift]
theorem shiftNorm (N : Finset Z) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n ∈ N, ‖shift n‖ ≤ M :=
  ⟨∑ n ∈ N, ‖shift n‖,Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun _ m => Finset.single_le_sum (f := fun n => ‖shift n‖) (fun _ _ => norm_nonneg _) m⟩

set_option maxHeartbeats 4000000 in
theorem nearAll {k : NNReal} {ξ : ℝ} (hu : LipschitzWith k u) (hs : ContDiff ℝ ∞ u) (ha : X A ≤ 1)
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
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (hv : LipschitzWith c.toNNReal v) (per : AffPer A v) (eq : EqOn v u K)
    (hx : 0 < ξ) (hξ : ξ < 1/2) (ms : ∀ i, MeasurableSet (lineS u K c i)) {t : ℝ} (ht : 0 < t) :
    ∃ β > (0:ℝ), ∃ B D : ℝ → Set Plane,
      (∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε (nearPart u K c ξ ε β ∩ B ε) ≤ t) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε ((nearPart u K c ξ ε β \ B ε) ∩ D ε) ≤ t) ∧
      (∃ (ρ : Measure Plane) (len α : Plane → ℝ) (I : Set EndIndex) (p : EndIndex → Plane) (d : EndIndex → ℝ),
        (MeasurableSet I ∧ I ⊆ nearOwner (direction ∘ bothEnds (lineMark u K c)) (endX u) c ∧
        Measurable p ∧ Measurable d ∧
        Measurable (fun x => len x*(Y (jacobian u x)+c)*α x) ∧
        Integrable (fun x => len x*(Y (jacobian u x)+c)*α x) ρ ∧
        ρ ≤ Measure.map p (((lineBase u K c).restrict I).withDensity (fun z => ENNReal.ofReal (d z))) ∧
        (∀ᵐ z ∂(lineBase u K c).restrict I, 0 ≤ d z ∧
          (Y (jacobian u (p z))+c)*α (p z)*d z = edgeM u v K c z ∧ 0 ≤ edgeM u v K c z ∧
            len (p z) ≤ ‖(bothEnds (lineMark u K c) z).2‖)) ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O, debit u c ε (nearIn u K c ξ ε β (B ε) (D ε) O \ cutA u K c ξ ε) ≤
          (1/2+ξ)*(∫ x, len x*(Y (jacobian u x)+c)*α x ∂ρ) + t) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O, ∀ x ∈ nearIn u K c ξ ε β (B ε) (D ε) O ∩ cutA u K c ξ ε,
        ∀ q ∈ cutA u K c ξ ε, ¬slack u c x q < ε*dist x q := by
  classical
  have h1 : ContDiff ℝ 1 u := hs.of_le (by simp)
  obtain ⟨F,hF,good⟩ := goodT hu hs ha hp hc hk N1 N2 N3 reg hξ
  obtain ⟨lam,hl,κ,hκ,good⟩ := good t ht
  have n1 (x) (l : X (jacobian u x) = c) : |Y (jacobian u x)| < c := by
    obtain ⟨g₁,hg₁,r₁,h₁,n₁⟩ := N1
    have := n₁ x (by rw [l,sub_self,abs_zero];exact h₁);linarith
  have n2 (x) (l : X (jacobian u x) = c) : 0 < ‖fderiv ℝ F[u] x‖ := by
    obtain ⟨m₂,hm₂,r₂,h₂,n₂⟩ := N2
    exact hm₂.trans_le (n₂ x (by rw [l,sub_self,abs_zero];exact h₂))
  have C := slopeCurve (K := K) hs hc hk reg n1 n2 hl
  set S := slopeSet u c lam with hS
  letI := bandFinite hs hp n1 n2 N3
  let δ := ENNReal.ofReal (t/(2*F))
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨r,hr,R₀,pk⟩ := pick C ha hp hl hS (curveMeasure8 u c) Measure.restrict_le_self hδ
  obtain ⟨a₀,ha₀,low⟩ := lengthLow hs hc C.k C.lev C.gap' C.trans
  obtain ⟨γ,hγ,P,P₀,P₂,S₂,U,L,pk⟩ := pk a₀ ha₀
  have h := pk.inw
  have PS := h.PP.trans h.P₀S
  obtain ⟨Q,hQ,far⟩ := partnerBound h1.continuous ha hp hc
  have Sb : S ⊆ band8 u c := fun x m => ⟨m.1.1,m.1.2⟩
  have finP : μH[1] P ≠ (⊤ : ℝ≥0∞) := by
    refine measure_ne_top_of_subset (PS.trans Sb) ?_
    have := measure_ne_top (curveMeasure8 u c) univ
    rwa [curveMeasure8,Measure.restrict_apply_univ] at this
  let R := 5+Q
  obtain ⟨rad,hrad,ch⟩ := h.charts hκ ha₀ R hx
  obtain ⟨M,cen,n,E,fE,dj,N,mis⟩ := cells h.kP finP rad hrad hδ
  choose q qn qE loc using fun i => ch (cen i) (fE i).1 (n i) (E i) (fE i).2.1 (fE i).2.2.1 (fE i).2.2.2.1 (fE i).2.2.2.2
  have htM : 0 < t/((M:ℝ)+1) := by positivity
  choose bi hbi loc using fun i => loc i _ htM
  obtain ⟨b₁,hb₁,pb₁⟩ : ∃ b > (0:ℝ), ∀ i, b < bi i := by
    have : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, x < bi i := eventually_all.mpr fun i => by
      filter_upwards [Ioo_mem_nhdsGT (hbi i)] with x hx using hx.2
    obtain ⟨b,p,q⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨b,q,p⟩
  obtain ⟨b₂,hb₂,second⟩ := h.secondNone hκ ha₀ R hx hξ
  obtain ⟨b₃,hb₃,out⟩ := C.outNone pk.s₂ pk.S₂S pk.two₂ hr pk.partner hκ
  obtain ⟨b₄,hb₄,hit⟩ := hitOpen hs hk.1 C.k ha₀ R pk.op pk.sub
  let b := min (min b₁ b₂) (min b₃ b₄)
  have hb : 0 < b := by positivity
  have l1 : b ≤ b₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : b ≤ b₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : b ≤ b₃ := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : b ≤ b₄ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨β,hβ,B,π,ev⟩ := good γ hγ.1 (min (b/2) (min a₀ 1)) (by positivity)
  let P₁ := ⋃ i, ⋃ m ∈ N, (fun x : Plane => x-shift m) ⁻¹' E i
  have cP₁ : IsClosed P₁ := isClosed_iUnion_of_finite fun i =>
    N.finite_toSet.isClosed_biUnion fun m _ => (fE i).2.1.isClosed.preimage (by fun_prop)
  let D := fun ε => {p | π ε p ∉ P₁ ∪ P₂}
  have small : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < c ∧ ε ≤ (c-1)/2 ∧ ε*Q < b/2 := by
    have c0 : 0 < c-1 := by linarith
    filter_upwards [Ioo_mem_nhdsGT (show 0 < min ((c-1)/2) (b/(2*Q)) by positivity)] with ε he
    have e1 := he.2.trans_le (min_le_left _ _)
    have e2 := he.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at e2
    exact ⟨he.1,by linarith,e1.le,by linarith⟩
  -- all pairs of good points are thick
  have pair : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ (nearPart u K c ξ ε β \ B ε) ∩ cell,
      π ε p ∈ S ∧ p ∈ K ∧ 0 < c-X (jacobian u p) ∧ κ*dist p (π ε p) ≤ c-X (jacobian u p) ∧
      dist p (π ε p) < b/2 ∧ dist p (π ε p) < 1 ∧
      ∀ y ∈ K, p ≠ y → slack u c p y < ε*dist p y → a₀ ≤ dist p y ∧ a₀ ≤ dist (u p) (u y) ∧
        dist p y ≤ Q ∧ |slack u c p y| < b/2 ∧ tilt u c p y ≤ γ := by
    filter_upwards [ev,small] with ε e he
    obtain ⟨he,hεc,hε1,hεb⟩ := he
    intro p mp
    obtain ⟨g,sS,ds,dk,ti⟩ := e.2.2 p mp
    have pK : p ∈ K := mp.1.1.1.1
    refine ⟨sS,pK,by linarith,dk,ds.trans_le (min_le_left _ _),
      ds.trans_le ((min_le_right _ _).trans (min_le_right _ _)),fun y my ne sl => ?_⟩
    have tl := (ti y my sl).le
    have d1 := low _ sS p y (ds.trans_le ((min_le_right _ _).trans (min_le_left _ _))) ε he hεc ne g
      (reg y my) (tl.trans hγ.2.le) sl
    have d2 := far ε hε1 p y sl
    have s0 : 0 ≤ slack u c p y := by
      have := hk.2.2.dist_le_mul p pK y my
      rw [Real.coe_toNNReal _ C.cp.le] at this
      unfold slack;linarith
    refine ⟨d1,?_,d2,?_,tl⟩
    · have := mul_le_mul_of_nonneg_right hε1 (dist_nonneg (x := p) (y := y))
      have : 0 ≤ (c-1)/2*dist p y := mul_nonneg (by linarith) dist_nonneg
      unfold slack at sl
      linarith
    · rw [abs_of_nonneg s0]
      have := mul_le_mul_of_nonneg_left d2 he.le
      linarith
  have Pn (x) (m : x ∈ P) : ‖x‖ ≤ 3 := mem_closedBall_zero_iff.mp (PS m).1.1
  -- translated pair at a piece
  have moved : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ (nearPart u K c ξ ε β \ B ε) ∩ cell, ∀ i, ∀ m : Z,
      π ε p-shift m ∈ E i → ∀ y ∈ K, p ≠ y → slack u c p y < ε*dist p y →
      let s' := π ε p-shift m
      let p' := p+shift (-m)
      let y' := y+shift (-m)
      (s',p',y') ∈ thickPairs u K P c γ a₀ R ∧ pairError u c (s',p',y') < b ∧ 0 < c-X (jacobian u p') ∧
        κ*dist p' s' ≤ c-X (jacobian u p') := by
    filter_upwards [pair] with ε e
    intro p mp i m me y my ne sl s' p' y'
    obtain ⟨_,pK,gp,dk,ds,ds1,pr⟩ := e p mp
    obtain ⟨d1,d2,d3,d4,tl⟩ := pr y my ne sl
    have es : s' = π ε p+shift (-m) := by rw [shiftNeg,← sub_eq_add_neg]
    have dd : dist p' s' = dist p (π ε p) := by rw [es];exact dist_add_right _ _ _
    have sP := (fE i).2.2.1 me
    have np : ‖p'‖ ≤ 4 := by
      have := norm_le_norm_add_norm_sub' p' s'
      rw [← dist_eq_norm p' s',dd] at this
      linarith [Pn _ sP]
    have dy : dist p' y' = dist p y := dist_add_right _ _ _
    have ny : ‖y'‖ ≤ 4+Q := by
      have := norm_le_norm_add_norm_sub' y' p'
      rw [← dist_eq_norm y' p',dist_comm y' p',dy] at this
      linarith
    have du : dist (u p') (u y') = dist (u p) (u y) := by
      unfold AffPer at hp
      change dist (u (p+shift (-m))) (u (y+shift (-m))) = _
      rw [hp,hp,dist_add_right]
    refine ⟨⟨sP,⟨hk.2.1 p pK _,mem_closedBall_zero_iff.mpr (by unfold R;linarith)⟩,
      ⟨hk.2.1 y my _,mem_closedBall_zero_iff.mpr (by unfold R;linarith)⟩,?_,?_,?_⟩,?_,?_,?_⟩
    · change a₀ ≤ dist p' y';rw [dy];exact d1
    · change a₀ ≤ dist (u p') (u y');rw [du];exact d2
    · change tilt u c (p+shift (-m)) (y+shift (-m)) ≤ γ;rw [tiltPer h1 hp];exact tl
    · change dist p' s'+|slack u c (p+shift (-m)) (y+shift (-m))| < b
      rw [dd,slackPer hp];linarith
    · change 0 < c-X (jacobian u (p+shift (-m)));rw [jacPeriodic h1 hp];exact gp
    · rw [dd];change _ ≤ c-X (jacobian u (p+shift (-m)));rw [jacPeriodic h1 hp];exact dk
  -- the outward part is empty
  have noOut : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ (nearPart u K c ξ ε β \ B ε) ∩ cell, π ε p ∉ P₂ := by
    filter_upwards [pair] with ε e
    intro p mp m
    obtain ⟨_,pK,gp,dk,ds,_⟩ := e p mp
    have := out p pK _ m (ds.trans (by linarith)) dk
    linarith
  have parts : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O, ∀ p ∈ nearIn u K c ξ ε β (B ε ∪ cellᶜ) (D ε) O,
      p ∈ (nearPart u K c ξ ε β \ B ε) ∩ cell ∧ ∃ i m, π ε p-shift m ∈ E i := by
    filter_upwards [noOut] with ε e
    intro O p mp
    have a1 := mp.1.1.2
    simp only [mem_union,mem_compl_iff,not_or,not_not] at a1
    have m0 : p ∈ (nearPart u K c ξ ε β \ B ε) ∩ cell := ⟨⟨mp.1.1.1,a1.1⟩,a1.2⟩
    have a2 := mp.1.2
    simp only [D,mem_ofPred_eq,not_not] at a2
    rcases a2 with a2|a2
    · obtain ⟨i,a2⟩ := mem_iUnion.mp a2
      obtain ⟨m,_,a2⟩ := mem_iUnion₂.mp a2
      exact ⟨m0,i,m,a2⟩
    · exact (e p m0 a2).elim
  refine ⟨β,hβ,fun ε => B ε ∪ cellᶜ,D,?_,?_,?_,?_⟩
  · filter_upwards [ev] with ε e
    have : nearPart u K c ξ ε β ∩ (B ε ∪ cellᶜ) ∩ cell = nearPart u K c ξ ε β ∩ B ε ∩ cell := by
      ext x;simp only [mem_inter_iff,mem_union,mem_compl_iff];tauto
    rw [debitCell,this,← debitCell];exact e.1
  · filter_upwards [ev,pair,small] with ε e pr he
    rw [debitCell]
    have mE : MeasurableSet (U \ (P₁ ∪ P₂)) := pk.op.measurableSet.diff (cP₁.measurableSet.union pk.k₂.measurableSet)
    refine (e.2.1 _ mE _ ?_ ?_).trans ?_
    · intro x m
      have a1 := m.1.1.2
      simp only [mem_union,mem_compl_iff,not_or,not_not] at a1
      exact ⟨⟨m.1.1.1,a1.1⟩,m.2⟩
    · intro x m
      have a1 := m.1.1.2
      simp only [mem_union,mem_compl_iff,not_or,not_not] at a1
      have m0 : x ∈ (nearPart u K c ξ ε β \ B ε) ∩ cell := ⟨⟨m.1.1.1,a1.1⟩,m.2⟩
      refine ⟨?_,m.1.2⟩
      obtain ⟨sS,pK,_,_,ds,_,pp⟩ := pr x m0
      obtain ⟨y,my,ne,sl,_⟩ := cutPartner hξ he.1 m.1.1.1.1
      obtain ⟨d1,d2,d3,d4,tl⟩ := pp y my ne sl
      have nx := cellNorm m.2
      have ny : ‖y‖ ≤ 2+Q := by
        have := norm_le_norm_add_norm_sub' y x
        rw [← dist_eq_norm,dist_comm] at this
        linarith
      refine hit (π ε x,x,y) ⟨sS,⟨pK,mem_closedBall_zero_iff.mpr ?_⟩,⟨my,mem_closedBall_zero_iff.mpr ?_⟩,d1,d2,tl⟩ ?_
      · unfold R;linarith
      · unfold R;linarith
      · change dist x (π ε x)+|slack u c x y| < b₄
        linarith
    · have sub : U \ (P₁ ∪ P₂) ⊆ (U \ (P ∪ P₂)) ∪ (P \ P₁) := by
        intro x m
        simp only [mem_union,Set.mem_sdiff] at m ⊢;tauto
      have m1 : curveMeasure8 u c (U \ (P₁ ∪ P₂)) ≤ ENNReal.ofReal (t/F) := by
        refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add pk.small
          ((Measure.restrict_apply_le _ _).trans mis)).trans_eq ?_))
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1;field_simp;ring
      have := ENNReal.toReal_le_of_le_ofReal (by positivity) m1
      calc F*(curveMeasure8 u c).real (U \ (P₁ ∪ P₂)) ≤ F*(t/F) := mul_le_mul_of_nonneg_left this hF.le
        _ = t := by field_simp
  · obtain ⟨ρ,len,α,I,p,d,c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := h.charge hγ.1.le ha hp hv eq per ms q (by
      intro i j ne
      change Disjoint ((fun x => x+shift (q i).n) ⁻¹' (q i).E) ((fun x => x+shift (q j).n) ⁻¹' (q j).E)
      rw [qn,qn,qE,qE];exact dj ne)
    refine ⟨ρ,len,α,I,p,d,⟨c1,c2,c3,c4,c5,c6,c7,c8⟩,?_⟩
    filter_upwards [parts,moved,small,eventually_all.mpr loc] with ε pt mv he lc
    intro O
    choose I iI cov bd using lc
    refine (foldDebit hu hs hp he.1 I iI ?_).trans ?_
    · intro x m
      obtain ⟨m0,i,m',mE⟩ := pt O x m.1.1
      obtain ⟨y,my,ne,sl,sl'⟩ := cutPartner hξ he.1 m0.1.1.1
      obtain ⟨tp,pe,g,dk⟩ := mv x m0 i m' mE y my ne sl
      refine ⟨i,-m',cov i _ mE _ _ tp (pe.trans (l1.trans_lt (pb₁ i))) g dk ?_⟩
      rw [slackPer hp,dist_add_right]
      exact sl' m.1.2
    · refine (Finset.sum_le_sum fun i _ => bd i).trans ?_
      rw [Finset.sum_add_distrib,← Finset.mul_sum,c9,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have : (M:ℝ)*(t/((M:ℝ)+1)) ≤ t := by
        rw [mul_div_assoc',div_le_iff₀ (by positivity)];nlinarith
      linarith
  · filter_upwards [parts,moved,small] with ε pt mv he
    intro O x m y my sl
    obtain ⟨m0,i,m',mE⟩ := pt O x m.1
    have ne : x ≠ y := by
      rintro rfl
      simp [slack] at sl
    obtain ⟨tp,pe,g,dk⟩ := mv x m0 i m' mE y my.1 ne sl
    have := second ε he.1 _ _ _ tp (pe.trans_le l2) g dk
      (cutPer h1.continuous hp hk ξ ε x m.2 _) (cutPer h1.continuous hp hk ξ ε y my _)
    rw [slackPer hp,dist_add_right] at this
    exact sl.not_ge this
#print axioms nearAll
