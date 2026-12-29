import MInC
import KBad
import KSelect
import KPatch
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}

structure Pick (u : Plane → Plane) (K S : Set Plane) (c γ r R : ℝ) (ρ : Measure Plane) (δ : ℝ≥0∞)
    (P P₀ P₂ S₂ U : Set Plane) (L : Plane → ℝ) : Prop where
  inw : Inward u K S c γ P P₀ L
  k₂ : IsCompact P₂
  s₂ : P₂ ⊆ S
  S₂S : S₂ ⊆ S
  two₂ : TwoSided F[u] c P₂ S₂
  partner : ∀ y ∈ S₂, y ∈ K ∧ ∃ q ∈ K, ‖q‖ ≤ R ∧ r ≤ dist y q ∧ slack u c y q = 0 ∧
      0 ≤ levelDir u y q ∧ tilt u c y q ≤ 0
  op : IsOpen U
  sub : partnerSet u K (S ∩ K) c (-1) γ ∪ partnerSet u K (S ∩ K) c 1 γ ⊆ U
  small : ρ (U \ (P ∪ P₂)) ≤ δ

theorem compactPart {ρ : Measure Plane} [IsFiniteMeasure ρ] {P₀ N : Set Plane} (k : IsCompact P₀)
    (z : ρ (P₀ ∩ N) = 0) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ P ⊆ P₀ \ N, IsCompact P ∧ ρ (P₀ \ P) ≤ ε := by
  obtain ⟨N',s,m,z'⟩ := exists_measurable_superset_of_null z
  obtain ⟨P,a,b,d⟩ := (k.measurableSet.diff m).exists_isCompact_diff_lt (μ := ρ) (measure_ne_top _ _) he.ne'
  refine ⟨P,fun x h => ⟨(a h).1,fun n => (a h).2 (s ⟨(a h).1,n⟩)⟩,b,?_⟩
  have : P₀ \ P ⊆ ((P₀ \ N') \ P) ∪ N' := by
    intro x h
    by_cases w : x ∈ N'
    · exact Or.inr w
    · exact Or.inl ⟨⟨h.1,w⟩,h.2⟩
  refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
  rw [z',add_zero];exact d.le

set_option maxHeartbeats 1000000 in
theorem pick (C : Curve u K S c) (hA : X A ≤ 1) (hp : AffPer A u) {lam : ℝ} (hl : 0 < lam)
    (eS : S = gammaLevel u (closedBall 0 3 ∩ {p | X (jacobian u p) = c}) c lam)
    (ρ : Measure Plane) [IsFiniteMeasure ρ] (le : ρ ≤ μH[1]) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ r > (0:ℝ), ∃ R : ℝ, ∀ upper > (0:ℝ), ∃ γ ∈ Ioo (0:ℝ) upper, ∃ P P₀ P₂ S₂ U L,
      Pick u K S c γ r R ρ δ P P₀ P₂ S₂ U L := by
  have same : levelPatch u K (closedBall 0 3) c lam = S ∩ K := by
    rw [eS];unfold levelPatch gammaLevel
    ext x;simp only [mem_inter_iff,mem_ofPred_eq];tauto
  obtain ⟨kS,m,hm,r,hr,cp⟩ := gammaSigma C.hs hA hp C.hc C.hk.1 C.reg (isCompact_closedBall (0:Plane) 3)
    C.n1 C.n2 hl
  rw [same] at kS cp
  obtain ⟨R,bR⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp ((cp 1 0 hm.le).1.image continuous_snd).isBounded
  refine ⟨r,hr,R,?_⟩
  intro upper hu
  obtain ⟨γ₁,hγ₁,lock⟩ := C.lock
  let ε := δ/12
  have he : 0 < ε := ENNReal.div_pos hδ.ne' (by finiteness)
  have he2 : 0 < ε/2 := ENNReal.half_pos he.ne'
  obtain ⟨γ,hγ,γm,P₀,sP,k₀,cL,kB,rem,ends⟩ := selectPZero hm (fun s g l => (cp s g l).1) ρ he
    (show 0 < min γ₁ upper by positivity)
  set L := innerLength u K (S ∩ K) c
  have P₀SK : P₀ ⊆ S ∩ K := by
    intro x h
    obtain ⟨z,mz,rfl⟩ := (sP h).1
    exact mz.1
  have P₀S := P₀SK.trans inter_subset_left
  have P₀K := P₀SK.trans inter_subset_right
  have BS : partnerSet u K (S ∩ K) c 1 0 ⊆ S ∩ K := by
    rintro _ ⟨z,mz,rfl⟩;exact mz.1
  have C₀ := C.mono k₀ P₀S
  have C₂ := C.mono kB (BS.trans inter_subset_left)
  obtain ⟨N,zN,tight⟩ := tangentAE (C.hs.of_le (by simp)) C.cp C.hk k₀ P₀K C₀.lev C₀.sm (fun s _ => C.n2 s (C₀.lev s ‹_›))
  obtain ⟨P',sP',kP',rP'⟩ := compactPart (ρ := ρ) (N := N) k₀
    (le_antisymm ((measure_mono inter_subset_right).trans ((le N).trans zN.le)) bot_le) he2
  obtain ⟨P'',sP'',kP'',rP'',two⟩ := twoSide k₀ C₀.lev C₀.sm (fun s h => C.n2 s (C₀.lev s h)) (ε/2) he2
  obtain ⟨P₂,s₂,k₂,r₂,two₂⟩ := twoSide kB C₂.lev C₂.sm (fun s h => C.n2 s (C₂.lev s h)) ε he
  have h₁ : ρ (P₀ \ (P' ∩ P'')) ≤ ε := by
    rw [diff_inter]
    refine (measure_union_le _ _).trans ((add_le_add rP' ((le _).trans rP'')).trans ?_)
    rw [ENNReal.add_halves]
  have ma : MeasurableSet (partnerSet u K (S ∩ K) c (-1) γ ∪ partnerSet u K (S ∩ K) c 1 γ) :=
    (((cp (-1) γ γm).1.image continuous_fst).union ((cp 1 γ γm).1.image continuous_fst)).measurableSet
  obtain ⟨U,sU,op,_,sm⟩ := projectedRemainder ma (kP'.inter kP'') k₂ he rem h₁ ((le _).trans r₂)
  refine ⟨γ,⟨hγ.1,hγ.2.trans_le (min_le_right _ _)⟩,P' ∩ P'',P₀,P₂,partnerSet u K (S ∩ K) c 1 0,U,L,?_⟩
  refine ⟨?_,k₂,(s₂.trans BS).trans inter_subset_left,BS.trans inter_subset_left,two₂,?_,op,sU,sm.trans ?_⟩
  · refine ⟨C,kP'.inter kP'',k₀,inter_subset_right.trans sP'',P₀S,P₀K,cL,
      fun ν hν => ?_,?_,?_,fun s h => tight s (sP' h.1),?_,?_⟩
    · obtain ⟨d,hd,w⟩ := two ν hν
      exact ⟨d,hd,fun s m => w s m.2⟩
    · intro y my
      obtain ⟨q,⟨a,b,n,g,s,t⟩,e⟩ := (ends y my).1
      exact ⟨q,b,n,g,by dsimp only at s;linarith,t,e⟩
    · intro y my q mq n g s t
      exact (ends y my).2 q ⟨P₀SK my,mq,n,g,by dsimp only;linarith,t⟩
    · intro s ms q mq n g t
      by_contra! w
      exact (sP (sP'' ms.2)).2 ⟨(s,q),⟨P₀SK (sP'' ms.2),mq,n,g,by dsimp only;linarith,t⟩,rfl⟩
    · intro s ms ti r' mr n g l t q mq n' g' l' t'
      exact lock s ms ti r' mr n g l t q mq n' g' l' (t'.trans (hγ.2.le.trans (min_le_left _ _)))
  · rintro y ⟨z,mz,rfl⟩
    refine ⟨mz.1.2,z.2,mz.2.1,?_,((cp 1 0 hm.le).2 z mz).1,mz.2.2.2.1,?_,mz.2.2.2.2.2⟩
    · exact mem_closedBall_zero_iff.mp (bR ⟨z,mz,rfl⟩)
    · have := mz.2.2.2.2.1;linarith
  · calc ε+(ε+ε+ε)+(ε+ε) = 6*ε := by ring
      _ ≤ 12*ε := by gcongr;norm_num
      _ = δ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
#print axioms pick
