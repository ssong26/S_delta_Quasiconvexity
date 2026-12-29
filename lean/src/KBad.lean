import KSelect
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey

theorem projectedRemainder {ρ : Measure Plane} [IsFiniteMeasure ρ]
    {A B P₀ P₁ P₂ : Set Plane} (ma : MeasurableSet A)
    (k₁ : IsCompact P₁) (k₂ : IsCompact P₂) {ε : ENNReal} (he : 0 < ε)
    (h₀ : ρ (A \ (P₀ ∪ B)) ≤ ε+ε+ε) (h₁ : ρ (P₀ \ P₁) ≤ ε) (h₂ : ρ (B \ P₂) ≤ ε) :
    ∃ U ⊇ A, IsOpen U ∧ MeasurableSet (U \ (P₁ ∪ P₂)) ∧
      ρ (U \ (P₁ ∪ P₂)) ≤ ε+(ε+ε+ε)+(ε+ε) := by
  obtain ⟨U,sub,op,_,h⟩ := ma.exists_isOpen_sdiff_lt (measure_ne_top ρ A) he.ne'
  refine ⟨U,sub,op,op.measurableSet.diff (k₁.union k₂).measurableSet,?_⟩
  have i : U \ (P₁ ∪ P₂) ⊆
      ((U \ A) ∪ (A \ (P₀ ∪ B))) ∪ ((P₀ \ P₁) ∪ (B \ P₂)) := by
    intro x v
    simp only [Set.mem_union,Set.mem_sdiff] at v ⊢
    tauto
  exact (measure_mono i).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add h.le h₀))
    ((measure_union_le _ _).trans (add_le_add h₁ h₂))))

def missed (P : Set Plane) (π₀ : Plane → Plane) (d : Plane → ℝ) (C₁ : ℝ) :=
  {x | ∀ y ∈ P, C₁*d x < dist (π₀ x) y}

theorem nearBProjection {u : Plane → Plane} {c ξ β C C₁ t : ℝ}
    {K P U : Set Plane} {B : ℝ → Set Plane} {ρ : Measure Plane}
    {π₀ π₁ : ℝ → Plane → Plane} {d : ℝ → Plane → ℝ}
    (m : MeasurableSet (U \ P)) (small : C * ρ.real (U \ P) ≤ t)
    (hit : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ nearPart u K c ξ ε β \ B ε,
      π₁ ε x ∈ U ∧ dist (π₀ ε x) (π₁ ε x) ≤ C₁*d ε x)
    (perSigma : ∀ E : Set Plane, MeasurableSet E →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ H : Set Plane,
        H ⊆ nearPart u K c ξ ε β \ B ε → MapsTo (π₁ ε) H E →
        debit u c ε H ≤ C * ρ.real E) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), debit u c ε
      ((nearPart u K c ξ ε β \ B ε) ∩ missed P (π₀ ε) (d ε) C₁) ≤ t := by
  filter_upwards [hit,perSigma _ m] with ε a b
  refine (b _ inter_subset_left ?_).trans small
  intro x h
  obtain ⟨v,l⟩ := a x h.1
  exact ⟨v,fun k => (not_lt.mpr l) (h.2 _ k)⟩
#print axioms projectedRemainder
#print axioms nearBProjection

