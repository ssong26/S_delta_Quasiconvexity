import E1Stage
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal
noncomputable section
namespace Morrey
set_option maxHeartbeats 3000000 in
theorem postE1_reduction {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    {A : Mat} (hs : ContDiff ℝ ∞ u) (ha : X A ≤ 1) (hp : AffPer A u)
    {c₀ r m κ g₀ r₀ : ℝ} (hr : 0 < r) (hk₀ : 0 < κ) (ha₁ : 1 < c₀-r)
    (hg : 0 < g₀) (hr₀ : 0 < r₀)
    (N1 : ∀ c ∈ Icc (c₀-r) (c₀+r), ∀ p, |X (jacobian u p)-c| < r₀ →
      g₀ ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (hm : 0 < m)
    (N2 : ∀ c ∈ Icc (c₀-r) (c₀+r), ∀ p, |X (jacobian u p)-c| < r₀ →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    (ρ : ℝ → Measure Plane) [∀ c, IsFiniteMeasure (ρ c)]
    (len : ∀ c ∈ Icc (c₀-r) (c₀+r), ρ c = (μH[1] : Measure Plane).restrict (band8 u c))
    {L : ℝ} (hL : 0 < L) (total : ∀ c ∈ Icc (c₀-r) (c₀+r), (ρ c).real univ ≤ L)
    :
    let psi := fun _ : ℝ => psi8 u
    let alpha := fun _ : ℝ => alpha8 u
    let near := closest8 (fun x => X (jacobian u x))
    ∀ᶠ C : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
    ( ∀ c ∈ Icc (c₀-r) (c₀+r), 
      ∀ lam > (0:ℝ), MeasurableSet (low8 (alpha c) lam) ∧
        (ρ c).real (low8 (alpha c) lam) ≤ C*lam^κ) →
    (
      ∀ᶠ om₁ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η^2 < om₁ ∧
      ∀ᶠ Λ : ℝ in atTop, ∀ᶠ om in 𝓝[>] (0:ℝ), ∀ᶠ om₂ in 𝓝[>] (0:ℝ),
      ∃ B > (0:ℝ), ∀ᶠ C₀ : ℝ in atTop, 4*R ≤ C₀^2*η ∧
      ∃ D > (0:ℝ), ∀ᶠ γ₀ in 𝓝[>] (0:ℝ), ∀ᶠ lam in 𝓝[>] (0:ℝ),
      ∀ᶠ γ in 𝓝[>] (0:ℝ), γ ≤ γ₀ ∧ ∀ᶠ β in 𝓝[>] (0:ℝ),
      ∃ δ > (0:ℝ), ∀ c ∈ Icc (c₀-r) (c₀+r), ∀ K, allowed u c K →
      (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε ∈ Ioo (0:ℝ) δ,
      ∀ (raw : Plane → Plane) (side : Plane → Bool) (axis8 : Plane → Plane) (P : ℕ → ℕ → Set (Plane × Plane)) (I : ℕ → Finset Plane),
        let π := fun p => if gap8 u c p ≤ C₀*Real.sqrt ε then near c p else raw p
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
            π z.1 = π z'.1 → let r := dist z.1 (π z.1);         let r' := dist z'.1 (π z.1);         r' ≤ om*r → g z*r ≤ B*ε ∨ om₂*g z*r^2 < g z'*r'^2)
        let E4 : Prop := Integrable (w false) ρ ∧
          (∀ s, Summable (fun ij : hits8 P π side false s => dy8 ij.val.2/dy8 ij.val.1) ∧
            w false s ≤ B) ∧
          (∀ i j i' j', ∀ z ∈ P i j, ∀ z' ∈ P i' j', side z.1 = false → side z'.1 = false →
            π z.1 = π z'.1 → dist z'.1 (π z.1) ≤ om*dist z.1 (π z.1) →
            (gap8 u c z.1)^2 ≤ B*g z*g z')
      (∀ i, (↑(I i) : Set Plane).PairwiseDisjoint (fun e => closedBall e (η*Real.sqrt (dy8 i)/2))) →
      (∀ i j, IsSigmaCompact (P i j)) →
      (∀ i j o, IsSigmaCompact {s | (i,j) ∈ hits8 P π side o s}) →
      (∀ p ∈ (U \ (A ∪ T)) \ Z, ∃ i j q, (p,q) ∈ P i j) →
      (∀ i j, ∀ z ∈ P i j, let p := z.1; let s := π p
        z ∈ class8 u c ε β γ C₀ Λ K (alpha8 u) (near c) i j ∧
        axis8 p ∈ I i ∧ ‖axis8 p‖ = 1 ∧ dist (axis8 p) (rayDir p z.2) ≤ η*Real.sqrt (dy8 i) ∧
        projection8 (axis8 p) (side p) p s ∧ s ∈ band8 u c ∧
        m*alpha8 u s ≤ psi8 u s ∧ psi8 u s ≤ C*alpha8 u s ∧
        |gap8 u c p-psi8 u s*dist p s| ≤ psi8 u s*dist p s/10 ∧
        dist p s ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p s ≤ C*alpha8 u s/Λ^2 ∧
        Λ*Real.sqrt (dy8 i)/2 ≤ alpha8 u s) →
      E2 ∧ E3 ∧ E4) →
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
  intro psi alpha near
  filter_upwards [postD8_reduction hu hs ha hp hr hk₀ ha₁ hg hr₀ N1 hm N2 ρ len hL total psi,
    E1proof hs (show c₀-r ≤ c₀+r by linarith) ha₁ hm hg hr₀ N1 N2] with C f g
  filter_upwards [f] with R main
  intro length steps
  apply main length
  filter_upwards [steps] with om₁ a
  filter_upwards [a,g] with η b z
  refine ⟨b.1,?_⟩
  filter_upwards [b.2,z] with Λ l h
  filter_upwards [l] with om o
  filter_upwards [o] with om₂ t
  obtain ⟨B,hB,y⟩ := t
  refine ⟨B,hB,?_⟩
  filter_upwards [y,eventually_gt_atTop (0:ℝ)] with C₀ j h₀
  obtain ⟨j₁,D,hD,s⟩ := j
  refine ⟨j₁,D,hD,?_⟩
  filter_upwards [s] with γ₀ x
  filter_upwards [x] with lam w
  filter_upwards [w,h C₀ h₀] with γ v p
  refine ⟨v.1,?_⟩
  filter_upwards [v.2,p] with β e e'
  obtain ⟨δ,hδ,u₀⟩ := e
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro c hc K hk reg ε he
  obtain ⟨raw,side,axis,P,I,dis,ps,hits,cov,sel⟩ := e' c hc K hk reg ε ⟨he.1,(lt_min_iff.mp he.2).2⟩
  have rest := u₀ c hc K hk reg ε ⟨he.1,(lt_min_iff.mp he.2).1⟩ raw side axis P I dis ps hits cov sel
  refine ⟨raw,side,axis,P,⟨?_,ps,hits,fun i j _ m => (sel i j _ m).1,
    Eventually.of_forall cov,?_⟩,rest⟩
  · intro p m
    obtain ⟨i,j,q,t⟩ := cov p m
    obtain ⟨cl,_,n,d,pr,b,a₁,a₂,a₃,a₄,a₅,_⟩ := sel i j (p,q) t
    exact ⟨b.2,i,j,q,cl,n,d,pr,a₁,a₂,a₃,a₄,a₅⟩
  · intro i j z t
    obtain ⟨_,_,n,d,pr,b,a₁,a₂,a₃,a₄,a₅,_⟩ := sel i j z t
    exact ⟨axis z.1,n,d,pr,b.2,a₁,a₂,a₃,a₄,a₅⟩
#print axioms postE1_reduction
