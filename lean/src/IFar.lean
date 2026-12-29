import IPatch
import IPeriod
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}
theorem firstPatchSum {n : ℕ} (W : Fin n → Set Plane) {g : Plane → ℝ}
    (m : ∀ i, MeasurableSet (W i)) (ig : ∀ i, IntegrableOn g (W i) volume)
    (nn : ∀ i, ∀ x ∈ W i, 0 ≤ g x) {T : Set Plane} (sub : T ⊆ ⋃ i, W i) :
    (∫ x in T, g x) ≤ ∑ i, ∫ x in W i, g x := by
  have s (i) : disjointed W i ⊆ W i := disjointed_le W i
  have pos (i) : 0 ≤ᵐ[volume.restrict (W i)] g :=
    ae_restrict_of_forall_mem (m i) (nn i)
  have a : 0 ≤ᵐ[volume.restrict (⋃ i, W i)] g := by
    apply ae_restrict_of_forall_mem (MeasurableSet.iUnion m)
    intro x h
    obtain ⟨i,v⟩ := mem_iUnion.mp h
    exact nn i x v
  refine (setIntegral_mono_set (integrableOn_finite_iUnion.mpr ig) a
    (Eventually.of_forall sub)).trans ?_
  have md (i) : MeasurableSet (disjointed W i) := by
    rw [disjointed_apply,Finset.sup_eq_iSup]
    exact (m i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => m j)
  rw [← iUnion_disjointed,integral_iUnion_fintype md
    (disjoint_disjointed W) (fun i => (ig i).mono_set (s i))]
  exact Finset.sum_le_sum fun i _ => setIntegral_mono_set (ig i) (pos i) (Eventually.of_forall (s i))

theorem patchSum {k : NNReal} (hu : LipschitzWith k u) (hs : ContDiff ℝ 1 u)
    (hp : AffPer A u) (hk : allowed u c K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    {n : ℕ} (J : Fin n → Patch)
    (cover : ∀ x ∈ cell, ∀ d : Plane, ‖d‖ = 1 → ∃ i, x ∈ ((J i).2 : Set Plane) ∧
      d ∈ closedBall ((J i).1.1 : Plane) (min (J i).1.2 (β/(4*c))))
    (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    debit u c ε (farPart u K c ξ ε β \ cutA u K c ξ ε) ≤
      ∑ i, (∫ x in window u K c β ξ L ε (J i), -Gc c (jacobian u x)) / ε := by
  let g := fun x => -Gc c (jacobian u x)
  let S := released u K c ((1/2+ξ)*ε) ∩ farZone u c β
  have a := trimAllowed hu.continuous hp hk.1 hk.2.1 (c-(1/2+ξ)*ε)
  have ms : MeasurableSet S := (hk.1.measurableSet.diff a.1.measurableSet).inter (farMeas _ _ _)
  have p : PerSet S := by
    rintro x ⟨⟨b,l⟩,z⟩ n
    refine ⟨⟨hk.2.1 x b n,fun h => l ?_⟩,?_⟩
    · have r := a.2.1 _ h (-n)
      rwa [show shift (-n) = -shift n by ext i;simp [shift],← sub_eq_add_neg,add_sub_cancel_right] at r
    · change X (jacobian u (x+shift n)) ≤ c-β
      rw [jacPeriodic hs hp];exact z
  have pg : Per g := by intro x n;unfold g;rw [jacPeriodic hs hp]
  have cg : Continuous g := (gcC.comp (continuous_const.prodMk (jacSmooth hs))).neg
  have nn : 0 ≤ᵐ[μ.restrict S] g :=
    ae_restrict_of_forall_mem ms fun x h => (lossBound _ _ (reg _ h.1.1)).1
  have j : (∫ x in farPart u K c ξ ε β \ cutA u K c ξ ε, g x ∂μ) ≤ ∫ x in S, g x ∂μ :=
    setIntegral_mono_set (gcInt c hu).neg.integrableOn nn
      (Eventually.of_forall (fun _ h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩))
  rw [periodSet S ms p cg pg (offset L ε)] at j
  have sub : S ∩ (fun x => x+offset L ε) ⁻¹' cell ⊆ ⋃ i, window u K c β ξ L ε (J i) := by
    rintro x ⟨⟨m,h⟩,f⟩
    obtain ⟨q,y,my,l,b⟩ := (releaseIff _ _).mp m
    obtain ⟨i,d,r⟩ := cover _ f _ (rayUnit l.symm)
    exact mem_iUnion.mpr ⟨i,⟨q,h,y,my,l.symm,r,b⟩,f,d⟩
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (j.trans (firstPatchSum _
    (fun i => windowMeas hs hk.1 c β ξ L ε (J i))
    (fun i => windowI hs c β ξ L ε (J i) K)
    (fun _ _ h => (lossBound _ _ (reg _ h.1.1)).1) sub)) he.le

theorem farA {k : NNReal} (hu : LipschitzWith k u) (hs : ContDiff ℝ 1 u)
    (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (hb : 0 < β) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    ∃ δ > (0:ℝ), ∀ (n : ℕ) (J : Fin n → Patch),
      (∀ i, ∀ x ∈ ((J i).2 : Set Plane), ∀ y ∈ ((J i).2 : Set Plane), dist x y ≤ δ) →
      (∀ x ∈ cell, ∀ d : Plane, ‖d‖ = 1 → ∃ i, x ∈ ((J i).2 : Set Plane) ∧
        d ∈ closedBall ((J i).1.1 : Plane) (min (J i).1.2 (β/(4*c)))) →
      ∀ t > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
        debit u c ε (farPart u K c ξ ε β \ cutA u K c ξ ε) ≤
          (1/2+ξ)*(∑ i, bill u K c β (J i)) + t := by
  obtain ⟨R,hr,C,hC,base,gap⟩ := twoGaps hs ha hp hc hk hb hξ'
  refine ⟨R/2,half_pos hr,?_⟩
  intro n J small cover t ht
  have a : 0 < t/((n:ℝ)+1) := by positivity
  filter_upwards [eventually_all.mpr (fun i => patchBound hs ha hp hc hk hb hξ hξ' reg
    hr hC (small i) base gap a),self_mem_nhdsWithin] with ε h he
  refine (patchSum hu hs hp hk reg J cover (C+1) he).trans
    ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  apply add_le_add le_rfl
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  nlinarith
#print axioms firstPatchSum
#print axioms patchSum
#print axioms farA

