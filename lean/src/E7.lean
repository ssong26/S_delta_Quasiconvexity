import ELevels
import Mathlib.MeasureTheory.Measure.Hausdorff
import EDense
import ENear

open Filter Topology MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Morrey
theorem finiteGood (S : Set ℝ)
    (h : ∀ a b : ℝ, 1 < a → a < b → (S ∩ Icc a b).Finite) :
    ∀ᵐ x ∂volume, 1 < x → x ∉ S := by
  have g (a b : ℚ) : ∀ᵐ x ∂volume, 1 < (a:ℝ) → (a:ℝ) < b →
      x ∈ Icc (a:ℝ) (b:ℝ) → x ∉ S := by
    by_cases l : 1 < (a:ℝ) ∧ (a:ℝ) < b
    · have w : ∀ᵐ x ∂volume, x ∉ S ∩ Icc (a:ℝ) (b:ℝ) := by
        exact ae_iff.mpr (measure_mono_null (fun _ m => not_not.mp m)
          ((h _ _ l.1 l.2).countable.measure_zero (volume : Measure ℝ)))
      exact w.mono fun x m _ _ hx hs => m ⟨hs,hx⟩
    exact Eventually.of_forall fun _ p q => (l ⟨p,q⟩).elim
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (g a))] with x hx
  intro l
  obtain ⟨a,ha,ax⟩ := exists_rat_btwn l
  obtain ⟨b,hb⟩ := exists_rat_gt x
  exact hx a b ha (ax.trans hb) ⟨ax.le,hb.le⟩
#print axioms finiteGood

theorem E7_reduction (d : ℝ) (hd : 0 < d) (D : Set (Mat × (Plane → Plane)))
    (dense : ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ → ContDiff ℝ ∞ φ → X A < 1 →
      ∃ (B : ℕ → Mat) (ψ : ℕ → Plane → Plane) (M : NNReal),
        Tendsto B atTop (𝓝 A) ∧
        (∀ n, (B n,ψ n) ∈ D ∧ X (B n) < 1 ∧ LipschitzWith M (ψ n) ∧
          Periodic2 (ψ n) ∧ ContDiff ℝ ∞ (ψ n)) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => jacobian (ψ n) x) atTop (𝓝 (jacobian φ x)))

    (finite : ∀ A φ, (A,φ) ∈ D → ∀ a b : ℝ, 1 < a → a < b →
      ∃ F : Finset ℝ, ∀ c ∈ Icc a b, c ∉ F →
    (∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      g ≤ X (jacobian (deform A φ) p) - |Y (jacobian (deform A φ) p)|) ∧
    (∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖) ∧
    (∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ {x : Plane | ∀ i, x i ∈ Ico (0:ℝ) 1} | X (jacobian (deform A φ) p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian (deform A φ) p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ)))
    (near4 : ∀ A φ, (A,φ) ∈ D → X A < 1 → Periodic2 φ → ContDiff ℝ ∞ φ → ∀ c > 1, (
    (∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      g ≤ X (jacobian (deform A φ) p) - |Y (jacobian (deform A φ) p)|) ∧
    (∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖) ∧
    (∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ {x : Plane | ∀ i, x i ∈ Ico (0:ℝ) 1} | X (jacobian (deform A φ) p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian (deform A φ) p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ))) →
      ∃ β > 0, ∃ r > 0, ∃ B : ℝ, ∃ δ > 0, ∀ y ∈ Icc (c-r) (c+r), ∀ K,
        allowed (deform A φ) y K → (∀ p ∈ K, X (jacobian (deform A φ) p) ≤ y) →
        ∀ ε : ℝ, 0 < ε → ε < δ →
          (∫ p in released (deform A φ) K y ε \ {p | X (jacobian (deform A φ) p) ≤ y-β},
            -Gc y (jacobian (deform A φ) p) ∂μ) ≤ B*ε)
    (thm5 : ∀ A φ, (A,φ) ∈ D → X A < 1 → Periodic2 φ → ContDiff ℝ ∞ φ →
      ∀ c > 1, (
    (∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      g ≤ X (jacobian (deform A φ) p) - |Y (jacobian (deform A φ) p)|) ∧
    (∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖) ∧
    (∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ {x : Plane | ∀ i, x i ∈ Ico (0:ℝ) 1} | X (jacobian (deform A φ) p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian (deform A φ) p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ))) →
      volume {p : Plane | X (jacobian (deform A φ) p) = c} = 0 → ∀ K,
      allowed (deform A φ) c K → score (deform A φ) c K = bestH (deform A φ) c →
      (∀ p ∈ K, X (jacobian (deform A φ) p) ≤ c) →
      ∀ ξ : ℝ, 0 < ξ → ξ < 1/2 → ∀ η : ℝ, 0 < η →
        ∀ᶠ ε in 𝓝[>] (0:ℝ),
          lossK (deform A φ) c K (cutB (deform A φ) K c ξ ε) / ε ≤
          (1+2*ξ)*outsideGain (deform A φ) c K + η) :
    ∀ (A : Mat) (φ : Plane → Plane) {k : NNReal},
      LipschitzWith k φ → Periodic2 φ →
      S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  let D' := {z : Mat × (Plane → Plane) | z ∈ D ∧ X z.1 < 1 ∧
    (∃ k, LipschitzWith k z.2) ∧ Periodic2 z.2 ∧ ContDiff ℝ ∞ z.2}
  have smooth (A : Mat) (φ : Plane → Plane) (h : ContDiff ℝ ∞ φ) :
      ContDiff ℝ 1 (deform A φ) :=
    (action A).contDiff.add (h.of_le (by simp))
  apply dense_reduction d hd D'
  · intro A φ k hl hp hs hx
    obtain ⟨B,ψ,M,a,b,j⟩ := dense A φ hl hp hs hx
    refine ⟨B,ψ,M,a,fun n => ?_,j⟩
    obtain ⟨m,l,h,p,s⟩ := b n
    exact ⟨⟨m,l,⟨M,h⟩,p,s⟩,l,h,p,s⟩
  · rintro A φ ⟨m,l,⟨k,h⟩,p,s⟩ a b ha hab
    obtain ⟨F,hF⟩ := finite A φ m a b ha hab
    refine ⟨F,fun x hx he => ?_⟩
    have u : LipschitzWith (‖action A‖₊ + k) (deform A φ) := (action A).lipschitzWith.add h
    exact nearSlope u l.le (deformPer _ p) (smooth A φ s) (ha.trans hx.1)
      (near4 A φ m l p s x (ha.trans hx.1) (hF x ⟨hx.1.le,hx.2.le⟩ he))
  · rintro A φ ⟨m,l,⟨k,h⟩,p,s⟩
    have good := finiteGood {c | ¬(
    (∃ g > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      g ≤ X (jacobian (deform A φ) p) - |Y (jacobian (deform A φ) p)|) ∧
    (∃ m > (0:ℝ), ∃ r > (0:ℝ), ∀ p, |X (jacobian (deform A φ) p) - c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖) ∧
    (∃ C > (0:ℝ), ∃ κ ∈ Ioc (0:ℝ) 1, ∃ r > (0:ℝ), ∀ a : ℝ, |a-c| < r →
      ∀ L : ℝ, 0 < L → μH[1] {p ∈ {x : Plane | ∀ i, x i ∈ Ico (0:ℝ) 1} | X (jacobian (deform A φ) p) = a ∧
        ∃ τ : Plane, ‖τ‖ = 1 ∧ ‖action (jacobian (deform A φ) p) τ‖ = a ∧
          |fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p τ| ≤
            L * ‖fderiv ℝ (fun x => X (jacobian (deform A φ) x)) p‖} ≤ ENNReal.ofReal (C * L ^ κ)))} (by
      intro a b ha hab
      obtain ⟨F,hF⟩ := finite A φ m a b ha hab
      exact F.finite_toSet.subset fun c h => by
        by_contra z
        exact h.1 (hF c h.2 z))
    filter_upwards [good,levelsAE (smooth A φ s) (deformPer _ p)] with x hx levelNull
    intro hc
    have u : LipschitzWith (‖action A‖₊ + k) (deform A φ) := (action A).lipschitzWith.add h
    obtain ⟨K,hk,e,g⟩ := bestRegular u l.le (deformPer _ p) (smooth A φ s) hc
    exact sharpSlope u l.le (deformPer _ p) hc hk e (thm5 A φ m l p s x hc (not_not.mp (hx hc)) levelNull K hk e g)
#print axioms E7_reduction






