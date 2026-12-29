import KBend
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

theorem secondSlack {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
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
      (1+2*ξ)*ε*dist p q -
        (1/2+ξ)*ε*(d+D+(dist p q-dist p q₁)) -
        (G+c/(2*dist x q))*D^2 -
        ((H-ψ)+(dist t t₀/lam+C*(dist x s+d)/(lam*m))*ψ)*d^2/2 -
        c*(d^2*dist w (rayDir σ q₁)^2/(2*(dist σ q₁+d))) ≤ slack u c p q := by
  intro f
  obtain ⟨δ,hδ,C,hC,g⟩ := inwardSharp hs k gap
  obtain ⟨r,hr,G,hG,j⟩ := twoSideLevel hs k gap hc hm
  refine ⟨min δ r,lt_min hδ hr,C,hC,G,hG,?_⟩
  intro K p q s x y z σ q₁ t t₀ w ξ ε d D ψ lam H he hξ hd hl mp mq mq₁ ms mx lev nx ns
    hD ds pt ht n ray neq eq l left right pair n₁ reg tight pw sat curv
  have a := g s ms x t ht d hd (lt_min_iff.mp ds).1 q ray (pt ▸ neq) t₀ ψ lam m hl hm ns eq l
  change X (jacobian u x) = c at lev
  dsimp only at a
  rw [lev,← pt] at a
  have b := nearUpper hs hc hd n₁ reg tight sat curv
  rw [← pw] at b
  have d₁ : (1/2+ξ)*ε*dist p q₁ ≤ slack u c p q₁ := by
    unfold slack
    linarith [mp.2 q₁ mq₁]
  have e : dist p x = d := by
    rw [pt,dist_self_add_left,norm_smul,ht,mul_one,Real.norm_eq_abs,abs_of_pos hd]
  have dd := j x mx lev nx p q y z n neq left right D
    ((1/2+ξ)*ε*(dist p q-d-D)) (lt_min_iff.mp hD).2 (by
      intro z mz
      obtain ⟨h,v,t⟩ := pair z mz
      refine ⟨h,v,?_⟩
      have zq := mq.2 z t
      rw [dist_comm (u q),dist_comm q] at zq
      have h : dist p q-d-D ≤ dist z q := by
        linarith [dist_triangle p x q,dist_triangle x z q,dist_comm x z]
      unfold slack
      linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (1/2+ξ)*ε by positivity)])
  linarith only [a,dd,b,d₁]
#print axioms secondSlack

