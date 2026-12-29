import ESharp
import E13
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
abbrev EndIndex := ℕ × ℝ × Bool
def endKey (p q : Plane) := (proj p, ‖p-q‖⁻¹ • (p-q))
theorem sameEndKey (p q q' : Plane) (n : Z) {t : ℝ} (ht : 0 < t)
    (h : p+shift n-q' = t • (p-q)) : endKey (p+shift n) q' = endKey p q := by
  unfold endKey
  rw [projShift,h,norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne',mul_one]
def farOwner {n : ℕ} (key : EndIndex → Tor × Plane) (X₀ : Tor → ℝ) (c : ℝ)
    (group : Tor × Plane → Fin n) (i : Fin n) :=
  {z | X₀ (key z).1 < c ∧ group (key z) = i}
def nearOwner (key : EndIndex → Tor × Plane) (X₀ : Tor → ℝ) (c : ℝ) :=
  {z | X₀ (key z).1 = c}

theorem countOnce {n : ℕ} (ν : Measure EndIndex) [IsFiniteMeasure ν]
    (key : EndIndex → Tor × Plane) (X₀ : Tor → ℝ) (c : ℝ) (group : Tor × Plane → Fin n)
    (m : ∀ i, MeasurableSet (farOwner key X₀ c group i))
    (l : MeasurableSet (nearOwner key X₀ c)) :
    (∑ i, ν.real (farOwner key X₀ c group i)) + ν.real (nearOwner key X₀ c) ≤ ν.real univ := by
  have d : Pairwise (Function.onFun Disjoint (farOwner key X₀ c group)) := by
    intro i j ne
    exact disjoint_left.mpr fun z a b => ne (a.2.symm.trans b.2)
  have h : Disjoint (⋃ i, farOwner key X₀ c group i) (nearOwner key X₀ c) := by
    apply disjoint_left.mpr
    intro z hz e
    obtain ⟨i,a⟩ := mem_iUnion.mp hz
    exact a.1.ne e
  rw [← measureReal_iUnion_fintype d m,← measureReal_union h l]
  exact measureReal_mono (subset_univ _)
#print axioms sameEndKey
#print axioms countOnce
