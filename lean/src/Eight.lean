import EightSum
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey

set_option maxHeartbeats 1600000 in
theorem section8_reduction {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    {c ε β γ C₀ Λ η κ lam C Cγ D B m R ω ω₂ : ℝ}
    {K : Set Plane} (hk : allowed u c K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (he : 0 < ε) (hd : 0 ≤ D) (hb : 0 ≤ B)
    {ρ : Measure Plane} [IsFiniteMeasure ρ] (α ψ : Plane → ℝ)
    (π nearest : Plane → Plane) (side : Plane → Bool) (axis8 : Plane → Plane)
    (P : ℕ → ℕ → Set (Plane × Plane))
    (sm : MeasurableSet (low8 α lam)) (len : ρ.real (low8 α lam) ≤ C*lam^κ) :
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
    (A8) →
    (B1) →
    (B2) →
    (B3) →
    (B4) →
    (B1 → B2 → B3 → B4 → C8) →
    (C8 → D8) →
    (B2 → C8 → E1) →
    (C8 → E1 → E2) →
    (B1 → B2 → B3 → B4 → E1 → E2 → E3) →
    (B1 → B2 → B3 → B4 → E1 → E2 → E4) →
    let F := D+D*(B+B)
    (∫ p in released u K c ε \ farZone u c β, -Gc c (jacobian u p) ∂μ) ≤
        (Cγ*β+D*γ^(κ/2)+F*ρ.real univ)*ε ∧
    (∀ ξ : ℝ, ξ < 1/2 → ∀ E : Set Plane, MeasurableSet E →
      ∀ H ⊆ (nearPart u K c ξ ε β \ bad8 u c ε A T π α lam) ∩ cell,
        MapsTo π H E → debit u c ε H ≤ F*ρ.real E) ∧
    (∀ ξ : ℝ, ξ < 1/2 → debit u c ε (nearPart u K c ξ ε β ∩ bad8 u c ε A T π α lam) ≤
        Cγ*β+D*γ^(κ/2)+F*(C*lam^κ)+C*ε) ∧
    (∀ ξ : ℝ, ξ < 1/2 → ∀ p ∈ (nearPart u K c ξ ε β \ bad8 u c ε A T π α lam) ∩ cell,
      X (jacobian u (π p)) = c ∧ 4*ε < gap8 u c p ∧
      (p ∈ Z → π p = nearest p) ∧ (p ∉ Z → ∃ i j q, (p,q) ∈ class8 u c ε β γ C₀ Λ K α nearest i j ∧
          ‖axis8 p‖ = 1 ∧ dist (axis8 p) (rayDir p q) ≤ η*Real.sqrt (dy8 i) ∧
          p = π p + (if side p then dist p (π p) else -dist p (π p)) • axis8 p ∧
          m*α (π p) ≤ ψ (π p) ∧ ψ (π p) ≤ C*α (π p) ∧
          |gap8 u c p-ψ (π p)*dist p (π p)| ≤ ψ (π p)*dist p (π p)/10 ∧
          dist p (π p) ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p (π p) ≤ C*α (π p)/Λ^2)) := by
  intro U A Z T g V h w A8 B1 B2 B3 B4 C8 D8 E1 E2 E3 E4 a8 b1 b2 b3 b4 c8 d8 e1 e2 e3 e4 F
  have h0 := a8 
  have h1 := b1 
  have h2 := b2 
  have h3 := b3 
  have h4 := b4 
  have h5 := c8 h1 h2 h3 h4
  have h6 := d8 h5
  have h7 := e1 h2 h5
  have h8 := e2 h5 h7
  have h9 := e3 h1 h2 h3 h4 h7 h8
  have h10 := e4 h1 h2 h3 h4 h7 h8
  have i : ∀ o, Integrable (w o) ρ := by rintro (_|_);exact h10.1;exact h9.1
  have j : ∀ o, ∀ᵐ s ∂ρ, w o s ≤ B := by
    rintro (_|_)
    · exact Eventually.of_forall fun s => (h10.2.1 s).2
    · exact Eventually.of_forall fun s => (h9.2.1 s).2
  obtain ⟨p,q,r⟩ := sum8_reduction hu hk reg he hd hb sm len a8.2.1 a8.2.2.1 h6.1 a8.2.2.2.2 h8.1 i j
  have sub {ξ : ℝ} (l : ξ < 1/2) : nearPart u K c ξ ε β ∩ cell ⊆ U := by
    intro x a
    exact ⟨⟨cutRelease l he a.1.1,a.1.2⟩,a.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · have a := q U Subset.rfl
    unfold U drop8 at a
    rw [← debitCell] at a
    exact (div_le_iff₀ he).mp a
  · intro ξ l E me H s f
    refine p E me H ?_ f
    intro x a
    obtain ⟨⟨b,n⟩,z⟩ := s a
    exact ⟨sub l ⟨b,z⟩,fun y => n (Or.inl (Or.inl y))⟩
  · intro ξ l
    rw [debitCell]
    exact r _ (fun _ a => sub l ⟨a.1.1,a.2⟩) (fun _ a => a.1.2)
  · intro ξ l x m
    have h : x ∈ U \ (A ∪ T) :=
      ⟨sub l ⟨m.1.1,m.2⟩,fun a => m.1.2 (Or.inl (Or.inl a))⟩
    have x₀ : 4*ε < gap8 u c x := lt_of_not_ge fun j => m.1.2 (Or.inr j)
    by_cases v : x ∈ Z
    · have z := a8.1 x ⟨h,v⟩
      exact ⟨z.2,x₀,fun _ => z.1,fun a => (a v).elim⟩
    · have z := h7.1 x ⟨h,v⟩
      exact ⟨z.1,x₀,fun a => (v a).elim,fun _ => z.2⟩
#print axioms section8_reduction


