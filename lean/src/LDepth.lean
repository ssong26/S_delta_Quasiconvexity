import LBudget
open Set MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
theorem inwardDepth {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s))
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    let f := fun x => X (jacobian u x)
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ G > (0:ℝ),
    ∀ (K : Set Plane) (p q s x y z t t₀ : Plane) (d D ψ lam : ℝ),
      0 < d → 0 < lam →
      allowed u c K → q ∈ K →
      s ∈ S → x ∈ S → f x = c → m ≤ ‖fderiv ℝ f x‖ → m ≤ ‖fderiv ℝ f s‖ →
      D < δ → dist x s+d < δ → p = x+d • t → ‖t‖ = 1 → x ≠ q → x-q = dist x q • t →
      u p ≠ u q → ψ = -fderiv ℝ f s t₀ → lam*‖fderiv ℝ f s‖ ≤ ψ →
      areaSign 0 (levelNormal f x) (y-x) ≤ 0 → 0 ≤ areaSign 0 (levelNormal f x) (z-x) →
      (∀ a ∈ ({y,z} : Set Plane), f a = c ∧ dist a x ≤ D ∧ a ∈ K) →

      (1-dist t t₀/lam-C*(dist x s+d)/(lam*m))*ψ*d^2/2 -
        (G+c/(2*dist x q))*D^2 ≤ slack u c p q := by
  intro f
  obtain ⟨δ,hδ,C,hC,g⟩ := inwardSharp hs k gap
  obtain ⟨r,hr,G,hG,j⟩ := twoSideLevel hs k gap hc hm
  refine ⟨min δ r,lt_min hδ hr,C,hC,G,hG,?_⟩
  intro K p q s x y z t t₀ d D ψ lam hd hl hk mq ms mx lev nx ns hD ds pt ht n ray neq eq l left right pair
  have a := g s ms x t ht d hd (lt_min_iff.mp ds).1 q ray (pt ▸ neq) t₀ ψ lam m hl hm ns eq l
  change X (jacobian u x) = c at lev
  dsimp only at a
  rw [lev,← pt] at a
  have b := j x mx lev nx p q y z n neq left right D 0 (lt_min_iff.mp hD).2 (by
    intro r mr
    obtain ⟨e,f,w⟩ := pair r mr
    exact ⟨e,f,sub_nonneg.mpr (by simpa only [Real.coe_toNNReal _ hc.le] using hk.2.2.dist_le_mul r w q mq)⟩)
  linarith only [a,b]

theorem depthTransfer {A B ψ d r h η : ℝ} (hp : 0 < ψ) (hn : 0 < η) (hr : 0 ≤ r)
    (low : (1-A)*ψ*d^2/2 - B ≤ h)
    (angle : A*(1+η) ≤ η/3)
    (gap : B*(1+η) ≤ η*ψ*d^2/6)
    (coord : r^2 ≤ (1+η/3)*d^2) :
    ψ*r^2/2 ≤ (1+η)*h := by
  linarith only [gap,mul_le_mul_of_nonneg_left low (show 0 ≤ 1+η by positivity),
    mul_le_mul_of_nonneg_left angle (show 0 ≤ ψ*d^2 by positivity),
    mul_le_mul_of_nonneg_left coord hp.le]

theorem depthEnergy {A B ψ d h ε L : ℝ} (hp : 0 < ψ)
    (low : (1-A)*ψ*d^2/2 - B ≤ h) (high : h ≤ ε*L)
    (angle : A ≤ 1/4) (gap : B ≤ ψ*d^2/8) : ψ*d^2 ≤ 4*ε*L := by
  linarith only [low,high,gap,mul_le_mul_of_nonneg_left angle (show 0 ≤ ψ*d^2 by positivity)]
#print axioms inwardDepth
#print axioms depthTransfer
#print axioms depthEnergy

