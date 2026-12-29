import A8Thin
import Six8
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal
noncomputable section
namespace Morrey
set_option maxHeartbeats 3000000 in
theorem postA8_reduction {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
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
    (alpha psi : ℝ → Plane → ℝ) :
    let near := closest8 (fun x => X (jacobian u x))
    ∀ᶠ C : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
    ( ∀ c ∈ Icc (c₀-r) (c₀+r), 
      ∀ lam > (0:ℝ), MeasurableSet (low8 (alpha c) lam) ∧
        (ρ c).real (low8 (alpha c) lam) ≤ C*lam^κ) →
    (
      ∀ᶠ om₁ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η^2 < om₁ ∧
      ∀ᶠ Λ : ℝ in atTop, ∀ᶠ om in 𝓝[>] (0:ℝ), ∀ᶠ om₂ in 𝓝[>] (0:ℝ),
      ∃ B > (0:ℝ), ∀ᶠ C₀ : ℝ in atTop, 4*R ≤ C₀^2*η ∧
      ∃ D > (0:ℝ), (64*(c₀+r)/m)*C₀^2 ≤ D ∧ ∀ᶠ γ₀ in 𝓝[>] (0:ℝ), ∀ᶠ lam in 𝓝[>] (0:ℝ),
      ∀ᶠ γ in 𝓝[>] (0:ℝ), γ ≤ γ₀ ∧ ∀ᶠ β in 𝓝[>] (0:ℝ),
      ∃ δ > (0:ℝ), ∀ c ∈ Icc (c₀-r) (c₀+r), ∀ K, allowed u c K →
      (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε ∈ Ioo (0:ℝ) δ,
      ∃ (raw : Plane → Plane) (side : Plane → Bool) (axis8 : Plane → Plane) (P : ℕ → ℕ → Set (Plane × Plane)),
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
            π z.1 = π z'.1 → let r := dist z.1 (π z.1);         let r' := dist z'.1 (π z.1);         r' ≤ om*r → g z*r ≤ B*ε ∨ om₂*g z*r^2 < g z'*r'^2)
        let E4 : Prop := Integrable (w false) ρ ∧
          (∀ s, Summable (fun ij : hits8 P π side false s => dy8 ij.val.2/dy8 ij.val.1) ∧
            w false s ≤ B) ∧
          (∀ i j i' j', ∀ z ∈ P i j, ∀ z' ∈ P i' j', side z.1 = false → side z'.1 = false →
            π z.1 = π z'.1 → dist z'.1 (π z.1) ≤ om*dist z.1 (π z.1) →
            (gap8 u c z.1)^2 ≤ B*g z*g z')
        D8 ∧ E1 ∧ E2 ∧ E3 ∧ E4) →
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
  intro near
  have bp : 0 < c₀+r := by linarith
  let M := 64*(c₀+r)/m
  have mp : 0 < M := by unfold M;positivity
  filter_upwards [remaining8_reduction (m := m) hu hs ha hp hr hk₀ ha₁ hg hr₀ N1 ρ alpha psi near,
    eventually_ge_atTop L,eventually_ge_atTop (M*L*16)] with C f hC hM
  filter_upwards [f] with R main
  intro length steps
  apply main (fun c hc => ⟨(total c hc).trans hC,length c hc⟩)
  filter_upwards [steps] with om₁ a
  filter_upwards [a] with η b
  refine ⟨b.1,?_⟩
  filter_upwards [b.2] with Λ l
  filter_upwards [l] with om o
  filter_upwards [o] with om₂ t
  obtain ⟨B,hB,y⟩ := t
  refine ⟨B,hB,?_⟩
  filter_upwards [y,eventually_gt_atTop (0:ℝ)] with C₀ j h
  obtain ⟨j₁,D,hD,bd,s⟩ := j
  obtain ⟨d,hd,thin⟩ := thinCost8 hu hs ha₁ hm hg hr₀ h N1 N2 ρ len
  refine ⟨j₁,D,hD,?_⟩
  filter_upwards [s] with γ₀ x
  filter_upwards [x] with lam z
  filter_upwards [z,self_mem_nhdsWithin] with γ w w₁
  obtain ⟨Cγ,hγ,d',hd',high⟩ := highDebit8 hu hs ha hp ha₁
    (show c₀-r ≤ c₀+r by linarith) (show 0 < γ from w₁)
  refine ⟨w.1,Cγ,hγ,?_⟩
  filter_upwards [w.2,self_mem_nhdsWithin] with β e hb
  obtain ⟨δ,hδ,v⟩ := e
  refine ⟨min δ (min d d'),by positivity,?_⟩
  intro c hc K hk reg ε he
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp he.2
  obtain ⟨e₃,e₄⟩ := lt_min_iff.mp e₂
  obtain ⟨raw,side,axis8,P,rest⟩ := v c hc K hk reg ε ⟨he.1,e₁⟩
  let π := fun p => if gap8 u c p ≤ C₀*Real.sqrt ε then near c p else raw p
  obtain ⟨level,tiny,cost⟩ := thin c hc K reg ε ⟨he.1,e₃⟩ β
  have eq : ∀ p ∈ thin8 u c ε C₀, π p = near c p := fun _ i => ite_eq_left i
  refine ⟨π,side,axis8,P,⟨?_,?_,high c hc K hk reg ε β he.1 e₄ hb,?_,?_⟩,rest⟩
  · intro p i
    exact ⟨eq p i.2,by rw [eq p i.2];exact level p ⟨i.1.1,i.2⟩⟩
  · intro H sub t
    exact (tiny H sub t).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (total c hc) mp.le)
      (by norm_num : (0:ℝ) ≤ 16)).trans hM) he.1.le)
  · intro H sub t
    refine (cost univ MeasurableSet.univ H (fun _ i => ⟨sub i,t i⟩) (mapsTo_univ _ _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (total c hc) mp.le).trans
      (by linarith [mul_pos mp hL])) (sq_nonneg _)
  · intro E me H sub maps
    refine (cost E me H (fun _ i => ⟨(sub i).1.1,(sub i).2⟩) ?_).trans
      (mul_le_mul_of_nonneg_right bd measureReal_nonneg)
    intro p i
    change near c p ∈ E
    rw [← eq p (sub i).2]
    exact maps i
#print axioms postA8_reduction
