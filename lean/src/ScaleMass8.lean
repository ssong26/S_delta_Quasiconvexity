import ScalePair8
open Set MeasureTheory
noncomputable section
namespace Morrey

theorem integrableHits8 (P : ℕ → ℕ → Set (Plane × Plane)) (π : Plane → Plane)
    (side : Plane → Bool) (o : Bool) (ρ : Measure Plane) [IsFiniteMeasure ρ]
    (meas : ∀ i j, IsSigmaCompact {s | (i,j) ∈ hits8 P π side o s})
    {B : ℝ} (bd : ∀ s, mass8 P π side o s ≤ B) :
    Integrable (mass8 P π side o) ρ := by
  classical
  let f := fun ij : ℕ × ℕ => dy8 ij.2 / dy8 ij.1
  have m : Measurable (mass8 P π side o) := by
    have eq : mass8 P π side o = fun s => ∑' i, (hits8 P π side o s).indicator f i :=
      funext fun _ => tsum_subtype _ f
    rw [eq]
    apply Measurable.tsum
    intro i
    have h : (fun s => (hits8 P π side o s).indicator f i) =
        {s | i ∈ hits8 P π side o s}.indicator (fun _ => f i) := by
      ext s
      by_cases a : i ∈ hits8 P π side o s <;> simp [a]
    rw [h]
    obtain ⟨K,hK,e⟩ := meas i.1 i.2
    exact measurable_const.indicator (e ▸ MeasurableSet.iUnion fun n => (hK n).measurableSet)
  apply Integrable.mono' (integrable_const B) m.aestronglyMeasurable
  filter_upwards with s
  have hn : 0 ≤ mass8 P π side o s := tsum_nonneg fun _ => by unfold dy8; positivity
  rw [Real.norm_of_nonneg hn]
  exact bd s
#print axioms integrableHits8
