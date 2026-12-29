import EightSets
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem sum8_reduction {u : Plane → Plane} {k : NNReal} {K : Set Plane}
    {c ε β : ℝ} (hu : LipschitzWith k u) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c) (he : 0 < ε)
    {A T Z : Set Plane} {π : Plane → Plane} {α : Plane → ℝ}
    {ρ : Measure Plane} [IsFiniteMeasure ρ] {lam a d l C B : ℝ}
    (hc : 0 ≤ C) (hb : 0 ≤ B)
    (small : MeasurableSet (low8 α lam)) (len : ρ.real (low8 α lam) ≤ l)
    {b : ℝ} (tiny : ∀ H ⊆ drop8 u c ε β K, H ⊆ {p | gap8 u c p ≤ 4*ε} → debit u c ε H ≤ b)
    (high : ∀ H ⊆ drop8 u c ε β K, H ⊆ A → debit u c ε H ≤ a)
    (tan : ∀ H ⊆ drop8 u c ε β K \ A, H ⊆ T → debit u c ε H ≤ d)
    (thin : ∀ E : Set Plane, MeasurableSet E → ∀ H ⊆ (drop8 u c ε β K \ (A ∪ T)) ∩ Z,
      MapsTo π H E → debit u c ε H ≤ C * ρ.real E)
    {w : Bool → Plane → ℝ}
    (trans : ∀ E : Set Plane, MeasurableSet E → ∀ H ⊆ (drop8 u c ε β K \ (A ∪ T)) \ Z,
      MapsTo π H E → debit u c ε H ≤ C * ∫ s in E, w true s + w false s ∂ρ)
    (int : ∀ o, Integrable (w o) ρ)
    (bd : ∀ o, ∀ᵐ s ∂ρ, w o s ≤ B) :
    let D := C+C*(B+B)
    let U := drop8 u c ε β K
    (∀ E : Set Plane, MeasurableSet E → ∀ H ⊆ U \ (A ∪ T), MapsTo π H E →
      debit u c ε H ≤ D * ρ.real E) ∧
    (∀ H ⊆ U, debit u c ε H ≤ a+d+D*ρ.real univ) ∧
    (∀ H ⊆ U, H ⊆ bad8 u c ε A T π α lam → debit u c ε H ≤ a+d+D*l+b) := by
  intro D U
  have sub : U ⊆ K := fun _ h => h.1.1.1
  have p (E : Set Plane) (m : MeasurableSet E) (H : Set Plane) (s : H ⊆ U \ (A ∪ T))
      (f : MapsTo π H E) : debit u c ε H ≤ D * ρ.real E := by
    have j := debitCut hu hk.1 reg he (s.trans (sdiff_subset.trans sub)) Z
    have i : (∫ x in E, w true x + w false x ∂ρ) ≤ (B+B)*ρ.real E := by
      have h := integral_mono_ae (μ := ρ.restrict E)
        ((int true).integrableOn.add (int false).integrableOn)
        (integrable_const (B+B)) (ae_restrict_of_ae (by
          filter_upwards [bd true,bd false] with x y z
          exact add_le_add y z))
      rw [setIntegral_const,smul_eq_mul,mul_comm] at h
      exact h
    have v := thin E m (H ∩ Z) (fun _ x => ⟨s x.1,x.2⟩) (fun _ x => f x.1)
    have t := trans E m (H \ Z) (fun _ x => ⟨s x.1,x.2⟩) (fun _ x => f x.1)
    unfold D
    linarith only [j,v,t,mul_le_mul_of_nonneg_left i hc]
  have total (H : Set Plane) (s : H ⊆ U) (E : Set Plane) (m : MeasurableSet E)
      (f : MapsTo π ((H \ A) \ T) E) : debit u c ε H ≤ a+d+D*ρ.real E := by
    have j := debitCut hu hk.1 reg he (s.trans sub) A
    have j' := debitCut hu hk.1 reg he (sdiff_subset.trans (s.trans sub) : H \ A ⊆ K) T
    have x := high (H ∩ A) (inter_subset_left.trans s) inter_subset_right
    have y := tan ((H \ A) ∩ T) (fun _ h => ⟨s h.1.1,h.1.2⟩) inter_subset_right
    have z := p E m ((H \ A) \ T) (fun _ h => ⟨s h.1.1,fun v => v.elim h.1.2 h.2⟩) f
    linarith
  refine ⟨p,fun H s => total H s univ MeasurableSet.univ (fun _ _ => trivial),?_⟩
  intro H s b
  let J := {p | gap8 u c p ≤ 4*ε}
  have z := debitCut hu hk.1 reg he (s.trans sub) J
  have y := tiny (H ∩ J) (inter_subset_left.trans s) inter_subset_right
  have x : debit u c ε (H \ J) ≤ a+d+D*l := by
    refine (total (H \ J) (sdiff_subset.trans s) _ small ?_).trans (by unfold D;gcongr)
    intro x h
    exact ((b h.1.1.1).resolve_right h.1.1.2).resolve_left fun v => v.elim h.1.2 h.2
  linarith only [z,y,x]
#print axioms sum8_reduction
