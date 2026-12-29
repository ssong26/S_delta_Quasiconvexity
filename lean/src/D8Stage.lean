import D8Tube
import D8Total
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 3000000 in
theorem D8proof {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    {A : Mat} (hs : ContDiff ℝ ∞ u) (ha : X A ≤ 1) (hp : AffPer A u)
    {a B m g r κ : ℝ} (ha₁ : 1 < a) (hab : a ≤ B) (hm : 0 < m) (hg : 0 < g)
    (hr : 0 < r) (hk₀ : 0 < κ)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    (ρ : ℝ → Measure Plane) [∀ c, IsFiniteMeasure (ρ c)]
    (len : ∀ c ∈ Icc a B, ρ c = (μH[1] : Measure Plane).restrict (band8 u c))
    (α : ℝ → Plane → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (lip : ∀ c ∈ Icc a B, ∀ p ∈ band8 u c, ∀ q ∈ band8 u c, α c p ≤ α c q + L*dist p q) :
    let near := closest8 (fun x => X (jacobian u x))
    ∀ᶠ C : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ η in 𝓝[>] (0:ℝ),
    ∀ Λ > (0:ℝ), ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∃ D > (0:ℝ), ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ᶠ β in 𝓝[>] (0:ℝ),
    ∃ δ > (0:ℝ), ∀ c ∈ Icc a B,
      (∀ t > (0:ℝ), MeasurableSet (low8 (α c) t) ∧ (ρ c).real (low8 (α c) t) ≤ C*t^κ) →
      ∀ K, allowed u c K → (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε ∈ Ioo (0:ℝ) δ,
        let U := drop8 u c ε β K \ high8 u c ε β γ K
        (∀ H ⊆ U, H ⊆ tang8 u c ε β γ Λ K (α c) (near c) → debit u c ε H ≤ D*γ^(κ/2)) ∧
        (∀ i : ℕ, ∀ H ⊆ U,
          (∀ p ∈ H, ∃ q, (p,q) ∈ pairs8 u c ε β K ∧ tilt u c p q ∈ bin8 i ∧
            α c (near c p) ≤ Λ*Real.sqrt (dy8 i)) →
          debit u c ε H ≤ D*(dy8 i)^(κ/2)) := by
  intro near
  obtain ⟨M,hM,bd⟩ := globalBend hs hp
  have lipF : LipschitzWith ⟨M,hM.le⟩ (fderiv ℝ u) :=
    lipschitzWith_of_nnNorm_fderiv_le ((contDiff_infty_iff_fderiv.mp hs).2.differentiable (by simp))
      (fun x => bd x)
  have bp : 0 < B := by linarith
  filter_upwards [firstFive8 hs ha hp ha₁ hg hr N1,eventually_gt_atTop (0:ℝ)] with C f cp
  filter_upwards [f,eventually_gt_atTop (0:ℝ)] with R h rp
  filter_upwards [h,Ioo_mem_nhdsGT (show 0 < 1/(2*M) by positivity)] with η five small
  have ep := small.1
  intro Λ hl C₀ h₀
  obtain ⟨V,v,d,hd,tube⟩ := tangTube8 hs hm hg hr N1 N2 ep hl hL cp (κ := κ)
  have big : 24 ≤ g*(Real.sqrt (24/g))^2 := by
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hg.ne']
  obtain ⟨N,pack⟩ := stripCover8 hs ep hg (Real.sqrt_nonneg _) big
  obtain ⟨d₁,l₁,thin⟩ := thinCost8 hu hs ha₁ hm hg hr (show 0 < C₀ by linarith) N1 N2 ρ len
  let W := 64*B/m*C₀^2*C*Λ^κ + N*9*4*R/η*V*2*B
  have wp : 0 < W := by
    have : 0 < C₀ := by linarith
    unfold W;positivity
  let D := max W (W/(1-(1/2:ℝ)^(κ/2))*2^(κ/2))
  refine ⟨D,lt_max_of_lt_left wp,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (d/2) 1 by positivity)] with γ γs
  filter_upwards [Ioo_mem_nhdsGT hr] with β βs
  obtain ⟨g₁,g₂⟩ := lt_min_iff.mp γs.2
  obtain ⟨d₂,l₂,F⟩ := five C₀ h₀ γ β g₂.le βs.2
  refine ⟨min d₁ (min d₂ 1),by positivity,?_⟩
  intro c hc length K hk reg ε ee U
  have he := ee.1
  have pc : 0 < c := by linarith [hc.1]
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp ee.2
  have ec : ε < c := by linarith [hc.1,(lt_min_iff.mp e₂).2]
  have exit := (F c hc K hk reg ε ⟨he,(lt_min_iff.mp e₂).1⟩).2.2.2.2
  have low := (thin c hc K reg ε ⟨he,e₁⟩ β).2.2
  have one : ∀ i : ℕ, ∀ H ⊆ U,
      (∀ p ∈ H, ∃ q, (p,q) ∈ pairs8 u c ε β K ∧ tilt u c p q ∈ bin8 i ∧
        α c (near c p) ≤ Λ*Real.sqrt (dy8 i)) → debit u c ε H ≤ W*(dy8 i)^(κ/2) := by
    intro i H sub hit
    let G := dy8 i
    have gp : 0 < G := by unfold G dy8;positivity
    let Z := thin8 u c ε C₀
    let S := H \ Z
    have sk : H ⊆ K := fun _ j => (sub j).1.1.1.1
    have l := thinTangential8 hl (by positivity) length low i
      (H := H ∩ Z) (fun _ j => ⟨(sub j.1).1,j.2⟩) (by
        intro p j
        obtain ⟨q,_,_,a⟩ := hit p j.1
        exact a)
    unfold W
    rw [add_mul]
    refine (debitCut hu hk.1 reg he sk Z).trans (add_le_add l ?_)
    rcases S.eq_empty_or_nonempty with emp|⟨x,j⟩
    · change debit u c ε S ≤ _
      rw [emp]
      simp only [debit,setIntegral_empty,zero_div]
      change 0 ≤ _ * G^(κ/2)
      positivity
    have below (p) (j : p ∈ H) (q) (z : (p,q) ∈ pairs8 u c ε β K) : tilt u c p q < γ :=
      lt_of_not_ge fun w => (sub j).2 ⟨q,z,w⟩
    obtain ⟨q,z,b,_⟩ := hit x j.1
    have gd : G < d := by
      have l := b.1
      unfold dy8 at l
      rw [pow_succ] at l
      unfold G dy8
      linarith [below x j.1 q z]
    have sc : S ⊆ cell := fun _ j => (sub j.1).1.2
    have sg : ∀ p ∈ S, X (jacobian u p) ≤ c ∧ gap8 u c p ≤ G ∧
        α c (near c p) ≤ Λ*Real.sqrt G := by
      intro p j
      obtain ⟨q,z,b,l⟩ := hit p j.1
      exact ⟨reg _ (sk j.1),(gapTilt8 ec (p,q) z).trans b.2,l⟩
    have t := tube c hc G ⟨gp,gd⟩ (ρ c) inferInstance (len c hc) (α c) (lip c hc) length S sc sg
    have w := pack K S c ε β G (4*ε*R/G) hk.1 sc gp (by positivity) ec
      (fun p j => ⟨(sg p j).1,N1 c hc p (by
        have a : c-β < X (jacobian u p) := lt_of_not_ge (sub j.1).1.1.2
        rw [abs_lt];constructor <;> linarith [(sg p j).1,βs.2])⟩)
      (by
        intro p j x k l
        refine (lipF.dist_le_mul x p).trans ?_
        change M*dist x p ≤ G
        have r := (lt_div_iff₀ (by positivity : 0 < 2*M)).mp small.2
        linarith [mul_le_mul_of_nonneg_left l hM.le,mul_lt_mul_of_pos_right r gp])
      (by
        intro p j
        obtain ⟨q,z,b,l⟩ := hit p j.1
        exact ⟨q,z,b.2,fun e h a => (exit (p,q) ⟨z,below p j.1 q z,j.2⟩ i b e h a).2⟩)
    refine (layer8 hu hs pc hc.2 he gp.le sc (fun p j => (sg p j).1)
      (fun p j => (sg p j).2.1)).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (w.trans (mul_le_mul_of_nonneg_left t (by positivity))) (by positivity)) he.le).trans ?_
    change _ ≤ _ * G^(κ/2)
    exact le_of_eq (by field_simp)
  constructor
  · intro H sub t
    exact (totalTang8 hu hs pc he ec γs.1 (half_pos hk₀) wp.le hk.1 reg (α c) (near c)
      one H sub t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by have := γs.1;positivity))
  · intro i H sub t
    exact (one i H sub t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by unfold dy8;positivity))
#print axioms D8proof
