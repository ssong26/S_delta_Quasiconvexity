import EightLimits
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
set_option maxHeartbeats 2500000 in
theorem uniform8_reduction {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    {c₀ r C m R κ : ℝ} (hr : 0 < r) (hk₀ : 0 < κ)
    (ρ : ℝ → Measure Plane) [∀ c, IsFiniteMeasure (ρ c)]
    (alpha psi : ℝ → Plane → ℝ) (near : ℝ → Plane → Plane)
    (length : ∀ c ∈ Icc (c₀-r) (c₀+r), (ρ c).real univ ≤ C ∧
      ∀ lam > (0:ℝ), MeasurableSet (low8 (alpha c) lam) ∧
        (ρ c).real (low8 (alpha c) lam) ≤ C*lam^κ)
    (steps :
      ∀ᶠ ω₁ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η^2 < ω₁ ∧
      ∀ᶠ Λ : ℝ in atTop, ∀ᶠ ω in 𝓝[>] (0:ℝ), ∀ᶠ ω₂ in 𝓝[>] (0:ℝ),
      ∃ B > (0:ℝ), ∀ᶠ C₀ : ℝ in atTop, 4*R ≤ C₀^2*η ∧
      ∃ D > (0:ℝ), ∀ᶠ γ₀ in 𝓝[>] (0:ℝ), ∀ᶠ lam in 𝓝[>] (0:ℝ),
      ∀ᶠ γ in 𝓝[>] (0:ℝ), γ ≤ γ₀ ∧ ∃ Cγ > (0:ℝ), ∀ᶠ β in 𝓝[>] (0:ℝ),
      ∃ δ > (0:ℝ), ∀ c ∈ Icc (c₀-r) (c₀+r), ∀ K, allowed u c K →
      (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε ∈ Ioo (0:ℝ) δ,
      ∃ (π : Plane → Plane) (side : Plane → Bool) (axis8 : Plane → Plane) (P : ℕ → ℕ → Set (Plane × Plane)),
        let α := alpha c
        let ψ := psi c
        let nearest := near c
        let ρ := ρ c
        let U := drop8 u c ε β K
        let A := high8 u c ε β γ K
        let Z := thin8 u c ε C₀
        let T := tang8 u c ε β γ Λ K α nearest
        let g := fun z : Plane × Plane => tilt u c z.1 z.2
        let V := {z ∈ pairs8 u c ε β K | g z < γ ∧ z.1 ∉ Z}
        let h := fun z : Plane × Plane => supportH u c z.1 z.2
        let w := mass8 P π side
        let A8 : Prop :=
          (∀ p ∈ (U \ (A ∪ T)) ∩ Z, π p = nearest p ∧ X (jacobian u (π p)) = c) ∧
          (∀ H ⊆ U, H ⊆ {p | gap8 u c p ≤ 4*ε} → debit u c ε H ≤ C*ε) ∧
          (∀ H ⊆ U, H ⊆ A → debit u c ε H ≤ Cγ*β) ∧
          (∀ H ⊆ U, H ⊆ Z → debit u c ε H ≤ C*C₀^2) ∧
          (∀ E : Set Plane, MeasurableSet E → ∀ H ⊆ (U \ (A ∪ T)) ∩ Z,
            MapsTo π H E → debit u c ε H ≤ D * ρ.real E)
        let B1 : Prop := ∀ z ∈ V, Real.sqrt (g z) ≤ C*dist z.1 z.2
        let B2 : Prop := ∀ z ∈ V, ∃ v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
            fderiv ℝ u z.1 v = X (jacobian u z.1) • w ∧
            dist v (rayDir z.1 z.2) + dist w (rayDir (u z.1) (u z.2)) ≤ C*Real.sqrt (g z)
        let B3 : Prop := ∀ z ∈ V, fderiv ℝ (h z) z.1 (rayDir z.1 z.2) = g z ∧
            ‖fderiv ℝ (h z) z.1‖ ≤ C*Real.sqrt (g z)
        let B4 : Prop := ∀ z ∈ V, ∀ x : Plane, dist z.1 z.2/2 ≤ dist x z.2 → ∀ v : Plane,
            fderiv ℝ (fderiv ℝ (h z)) x v v =
              c/dist x z.2*(‖v‖^2-⟪rayDir x z.2,v⟫^2) -
                ⟪rayDir (u z.1) (u z.2),bend u x v⟫ ∧
            ‖bend u x v‖ ≤ C*‖v‖^2 ∧ c/dist x z.2 ≤ 2*c/dist z.1 z.2
        let C8 : Prop := ∀ z ∈ V, ∀ i, g z ∈ bin8 i → ∀ e : Plane, ‖e‖ = 1 →
            dist e (rayDir z.1 z.2) ≤ η*Real.sqrt (dy8 i) →
            (∀ x : Plane, dist x z.1 ≤ η*dy8 i → dy8 i/4 ≤ fderiv ℝ (h z) x e) ∧
            (∀ r ∈ Icc (4*ε*R/dy8 i) (η*dy8 i), z.1-r • e ∉ K)
        let D8 : Prop := (∀ H ⊆ U \ A, H ⊆ T → debit u c ε H ≤ D*γ^(κ/2)) ∧
          (∀ i : ℕ, ∀ H ⊆ U \ A,
            (∀ p ∈ H, ∃ q, (p,q) ∈ pairs8 u c ε β K ∧ tilt u c p q ∈ bin8 i ∧
              α (nearest p) ≤ Λ*Real.sqrt (dy8 i)) →
            debit u c ε H ≤ D*(dy8 i)^(κ/2))
        let E1 : Prop :=
          (∀ p ∈ (U \ (A ∪ T)) \ Z, X (jacobian u (π p)) = c ∧ ∃ i j q, (p,q) ∈ class8 u c ε β γ C₀ Λ K α nearest i j ∧
              ‖axis8 p‖ = 1 ∧ dist (axis8 p) (rayDir p q) ≤ η*Real.sqrt (dy8 i) ∧
              p = π p + (if side p then dist p (π p) else -dist p (π p)) • axis8 p ∧
              m*α (π p) ≤ ψ (π p) ∧ ψ (π p) ≤ C*α (π p) ∧
              |gap8 u c p-ψ (π p)*dist p (π p)| ≤ ψ (π p)*dist p (π p)/10 ∧
              dist p (π p) ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p (π p) ≤ C*α (π p)/Λ^2) ∧
          (∀ i j, IsSigmaCompact (P i j)) ∧
          (∀ i j o, IsSigmaCompact {s | (i,j) ∈ hits8 P π side o s}) ∧
          (∀ i j, P i j ⊆ class8 u c ε β γ C₀ Λ K α nearest i j) ∧
          (∀ᵐ p ∂volume, p ∈ (U \ (A ∪ T)) \ Z → ∃ i j q, (p,q) ∈ P i j) ∧
          (∀ i j, ∀ z ∈ P i j, let s := π z.1;         let r := dist z.1 s;         ∃ e : Plane, ‖e‖ = 1 ∧ dist e (rayDir z.1 z.2) ≤ η*Real.sqrt (dy8 i) ∧
              z.1 = s + (if side z.1 then r else -r) • e ∧ X (jacobian u s) = c ∧
              m*α s ≤ ψ s ∧ ψ s ≤ C*α s ∧
              |gap8 u c z.1-ψ s*r| ≤ ψ s*r/10 ∧
              r ≤ C*Real.sqrt (dy8 i)/Λ ∧ r ≤ C*α s/Λ^2)
        let E2 : Prop := (∀ E : Set Plane, MeasurableSet E → ∀ H ⊆ (U \ (A ∪ T)) \ Z,
            MapsTo π H E → debit u c ε H ≤ D * ∫ s in E, w true s + w false s ∂ρ) ∧
          (∀ i j o, ∀ E : Set Plane, MeasurableSet E → ∀ H : Set Plane,
            (∀ p ∈ H, π p ∈ E ∧ side p = o ∧ ∃ q, (p,q) ∈ P i j) →
            debit u c ε H ≤ D * ∫ s in E,
              {s | (i,j) ∈ hits8 P π side o s}.indicator
                (fun s => dy8 j/dy8 i*(α s+dy8 j/dy8 i)) s ∂ρ)
        let E3 : Prop := Integrable (w true) ρ ∧
          (∀ s, Summable (fun ij : hits8 P π side true s => dy8 ij.val.2/dy8 ij.val.1) ∧
            w true s ≤ B) ∧
          (∀ i j i' j', ∀ z ∈ P i j, ∀ z' ∈ P i' j', side z.1 = true → side z'.1 = true →
            π z.1 = π z'.1 → let r := dist z.1 (π z.1);         let r' := dist z'.1 (π z.1);         r' ≤ ω*r → g z*r ≤ B*ε ∨ ω₂*g z*r^2 < g z'*r'^2)
        let E4 : Prop := Integrable (w false) ρ ∧
          (∀ s, Summable (fun ij : hits8 P π side false s => dy8 ij.val.2/dy8 ij.val.1) ∧
            w false s ≤ B) ∧
          (∀ i j i' j', ∀ z ∈ P i j, ∀ z' ∈ P i' j', side z.1 = false → side z'.1 = false →
            π z.1 = π z'.1 → dist z'.1 (π z.1) ≤ ω*dist z.1 (π z.1) →
            (gap8 u c z.1)^2 ≤ B*g z*g z')
        A8 ∧ B1 ∧ B2 ∧ B3 ∧ B4 ∧ (B1 → B2 → B3 → B4 → C8) ∧
        (C8 → D8) ∧ (B2 → C8 → E1) ∧ (C8 → E1 → E2) ∧
        (B1 → B2 → B3 → B4 → E1 → E2 → E3) ∧ (B1 → B2 → B3 → B4 → E1 → E2 → E4)) :
    ∃ Λ > (0:ℝ), ∃ η C₀ : ℝ, ∃ F > (0:ℝ), ∀ t > (0:ℝ), ∀ᶠ lam in 𝓝[>] (0:ℝ), ∀ᶠ γ in 𝓝[>] (0:ℝ),
      ∀ᶠ β in 𝓝[>] (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ Icc (c₀-r) (c₀+r), ∀ K, allowed u c K →
      (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε ∈ Ioo (0:ℝ) δ,
      (∫ p in released u K c ε \ farZone u c β, -Gc c (jacobian u p) ∂μ) ≤ (t+F*C)*ε ∧
      ∃ (π : Plane → Plane) (side : Plane → Bool) (axis8 : Plane → Plane),
        let T := tang8 u c ε β γ Λ K (alpha c) (near c)
        let bad := bad8 u c ε (high8 u c ε β γ K) T π (alpha c) lam
        (∀ ξ : ℝ, ξ < 1/2 → debit u c ε (nearPart u K c ξ ε β ∩ bad) ≤ t) ∧
        (∀ ξ : ℝ, ξ < 1/2 → ∀ E : Set Plane, MeasurableSet E →
          ∀ H ⊆ (nearPart u K c ξ ε β \ bad) ∩ cell, MapsTo π H E →
            debit u c ε H ≤ F*(ρ c).real E) ∧
        (∀ ξ : ℝ, ξ < 1/2 → ∀ p ∈ (nearPart u K c ξ ε β \ bad) ∩ cell,
          X (jacobian u (π p)) = c ∧ 4*ε < gap8 u c p ∧
          (p ∈ thin8 u c ε C₀ → π p = near c p) ∧
          (p ∉ thin8 u c ε C₀ →
          ∃ i j q, (p,q) ∈ class8 u c ε β γ C₀ Λ K (alpha c) (near c) i j ∧
          ‖axis8 p‖ = 1 ∧ dist (axis8 p) (rayDir p q) ≤ η*Real.sqrt (dy8 i) ∧
          p = π p + (if side p then dist p (π p) else -dist p (π p)) • axis8 p ∧
          m*(alpha c) (π p) ≤ (psi c) (π p) ∧ (psi c) (π p) ≤ C*(alpha c) (π p) ∧
          |gap8 u c p-(psi c) (π p)*dist p (π p)| ≤ (psi c) (π p)*dist p (π p)/10 ∧
          dist p (π p) ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p (π p) ≤ C*(alpha c) (π p)/Λ^2)) := by
  obtain ⟨ω₁,s₁⟩ := steps.exists
  obtain ⟨η,_,s₂⟩ := s₁.exists
  obtain ⟨Λ,s₃,hΛ⟩ := (s₂.and (eventually_gt_atTop 0)).exists
  obtain ⟨ω,s₄⟩ := s₃.exists
  obtain ⟨ω₂,B,hB,s₅⟩ := s₄.exists
  obtain ⟨C₀,_,D,hD,s₆⟩ := s₅.exists
  obtain ⟨γ₀,s₇⟩ := s₆.exists
  let F := D+D*(B+B)
  have hf : 0 < F := by unfold F;positivity
  refine ⟨Λ,hΛ,η,C₀,F,hf,?_⟩
  intro t ht
  have p : 0 < t/4 := by positivity
  have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  filter_upwards [s₇,pos,tiny8 hk₀ p (F*C)] with lam s₈ hl l
  filter_upwards [s₈,tiny8 (half_pos hk₀) p D] with γ j g
  obtain ⟨_,Cγ,_,s₉⟩ := j
  filter_upwards [s₉,tiny8 one_pos p Cγ] with β v b
  obtain ⟨δ,hd,s⟩ := v
  rw [Real.rpow_one] at b
  obtain ⟨δ',hd',hδ'⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (tiny8 one_pos p C))
  refine ⟨min δ δ',lt_min hd hd',?_⟩
  intro c hc K hk reg ε he
  have tiny := hδ' (y := ε) (by rw [Real.dist_eq,sub_zero,abs_of_pos he.1];exact (lt_min_iff.mp he.2).2) he.1
  rw [Real.rpow_one] at tiny
  obtain ⟨π,side,axis8,P,a,b₁,b₂,b₃,b₄,j,v,e₁,e₂,e₃,e₄⟩ := s c hc K hk reg ε ⟨he.1,(lt_min_iff.mp he.2).1⟩
  obtain ⟨M,n⟩ := length c hc
  obtain ⟨sm,ll⟩ := n lam hl
  obtain ⟨x,y,z,geo⟩ := section8_reduction hu (ε := ε) (β := β) (γ := γ) (C₀ := C₀)
    (Λ := Λ) (η := η) (Cγ := Cγ) (m := m) (R := R) (ω := ω) (ω₂ := ω₂)
    hk reg he.1 hD.le hB.le (alpha c) (psi c) π (near c) side axis8 P sm ll a b₁ b₂ b₃ b₄ j v e₁ e₂ e₃ e₄
  refine ⟨x.trans (mul_le_mul_of_nonneg_right ?_ he.1.le),
    π,side,axis8,fun ξ h => (z ξ h).trans ?_,y,geo⟩
  · change Cγ*β+D*γ^(κ/2)+F*(ρ c).real univ ≤ t+F*C
    linarith only [b,g,mul_le_mul_of_nonneg_left M hf.le,ht]
  · change Cγ*β+D*γ^(κ/2)+F*(C*lam^κ)+C*ε ≤ t
    linarith only [b,g,l,tiny]
#print axioms uniform8_reduction


