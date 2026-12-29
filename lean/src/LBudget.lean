import LSpeed
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

theorem slackBudget {ξ ε L a d D ψ Δ B H V c w Q h : ℝ}
    (he : 0 < ε) (hx : 0 < ξ) (hx' : ξ < 1/2) (ha : 0 < a) (al : a ≤ L)
    (dd : d+D ≤ ξ*a/4) (len : Δ ≤ ξ*a/4)
    (energy : ψ*d^2 ≤ 4*ε*L)
    (bd : B*D^2 ≤ ξ*ψ*d^2/16)
    (bh : H-ψ ≤ ξ*ψ/8) (bv : V ≤ ξ/8) (hp : 0 ≤ ψ)
    (q : 0 < Q+d) (bw : c*w^2 ≤ ξ*ψ*(Q+d)/8)
    (low : (1+2*ξ)*ε*L - (1/2+ξ)*ε*(d+D+Δ) - B*D^2 -
      ((H-ψ)+V*ψ)*d^2/2 - c*(d^2*w^2/(2*(Q+d))) ≤ h) :
    ε*L < h := by
  have one : (1/2+ξ)*ε*(d+D+Δ) ≤ ε*(ξ*a/2) := by
    calc
      _ ≤ (1/2+ξ)*ε*(ξ*a/2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have two : ((H-ψ)+V*ψ)*d^2/2 ≤ ξ*ψ*d^2/8 := by
    have j : (H-ψ)+V*ψ ≤ ξ*ψ/4 := by linarith [mul_le_mul_of_nonneg_right bv hp]
    linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg d)]
  have three : c*(d^2*w^2/(2*(Q+d))) ≤ ξ*ψ*d^2/16 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right bw (sq_nonneg d)]
  exact secondAbsorb hx he ha al (E := ξ*ε*L + ε*(ξ*a/2)) le_rfl
    (by linarith only [one,two,three,low,bd,mul_le_mul_of_nonneg_left energy hx.le])
#print axioms slackBudget
theorem secondExclude {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s))
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    let f := fun x => X (jacobian u x)
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ G > (0:ℝ),
    ∀ (K : Set Plane) (p q s x y z σ q₁ t t₀ w : Plane) (ξ ε d D ψ lam H : ℝ),
      0 < ε → 0 < ξ → 0 < d → 0 < lam →
      p ∈ cutA u K c ξ ε → q ∈ cutA u K c ξ ε → q₁ ∈ K →
      s ∈ S → x ∈ S → f x = c → m ≤ ‖fderiv ℝ f x‖ → m ≤ ‖fderiv ℝ f s‖ →
      D < δ → dist x s+d < δ → p = x+d • t → ‖t‖ = 1 → x ≠ q → x-q = dist x q • t →
      u p ≠ u q → ψ = -fderiv ℝ f s t₀ → lam*‖fderiv ℝ f s‖ ≤ ψ →
      areaSign 0 (levelNormal f x) (y-x) ≤ 0 → 0 ≤ areaSign 0 (levelNormal f x) (z-x) →
      (∀ a ∈ ({y,z} : Set Plane), f a = c ∧ dist a x ≤ D ∧ a ∈ K) →
      σ ≠ q₁ → f σ ≤ c → slack u c σ q₁ = 0 → p = σ+d • w →
      fderiv ℝ u σ (rayDir σ q₁) = c • rayDir (u σ) (u q₁) →
      (∀ r ∈ Ioo (0:ℝ) d, -H ≤ ⟪rayDir (u σ) (u q₁),bend u (σ+r • w) w⟫) →

      ∀ a > (0:ℝ), a ≤ dist p q → ξ < 1/2 → d+D ≤ ξ*a/4 →
      dist p q - ξ*a/4 ≤ dist p q₁ → ψ*d^2 ≤ 4*ε*dist p q →
      (G+c/(2*dist x q))*D^2 ≤ ξ*ψ*d^2/16 → H-ψ ≤ ξ*ψ/8 →
      dist t t₀/lam+C*(dist x s+d)/(lam*m) ≤ ξ/8 →
      c*dist w (rayDir σ q₁)^2 ≤ ξ*ψ*(dist σ q₁+d)/8 →
      ε*dist p q < slack u c p q := by
  intro f
  obtain ⟨δ,hδ,C,hC,G,hG,j⟩ := secondSlack hs k gap hc hm
  refine ⟨δ,hδ,C,hC,G,hG,?_⟩
  intro K p q s x y z σ q₁ t t₀ w ξ ε d D ψ lam H he hξ hd hl mp mq mq₁ ms mx lev nx ns
    hD ds pt ht n ray neq eq l left right pair n₁ reg tight pw sat curv a ha al hx dd len energy bd bh bv bw
  have low := j K p q s x y z σ q₁ t t₀ w ξ ε d D ψ lam H he hξ hd hl mp mq mq₁ ms mx lev nx ns
    hD ds pt ht n ray neq eq l left right pair n₁ reg tight pw sat curv
  exact slackBudget he hξ hx ha al dd (by linarith only [len] : dist p q-dist p q₁ ≤ ξ*a/4)
    energy bd bh bv ((mul_nonneg hl.le (norm_nonneg _)).trans l)
    (add_pos_of_nonneg_of_pos dist_nonneg hd) bw low
#print axioms secondExclude
