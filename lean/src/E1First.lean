import PostD8
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

abbrev Triple8 := (Plane × Plane) × Plane
def base8 (z : Triple8) := z.1.1
def first8 (H : ℕ → Set Triple8) (n : ℕ) :=
  H n ∩ base8 ⁻¹' (⋃ j ∈ Iio n, base8 '' H j)ᶜ

theorem openSigma8 {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
    {S : Set X} (h : IsOpen S) : IsSigmaCompact S := by
  letI : LocallyCompactSpace S := h.locallyCompactSpace
  simpa using (isSigmaCompact_range (continuous_subtype_val (p := fun x => x ∈ S)))

theorem firstSigma8 {H : ℕ → Set Triple8} (k : ∀ n, IsCompact (H n)) (n : ℕ) :
    IsSigmaCompact (first8 H n) := by
  have b : Continuous base8 := continuous_fst.fst
  have cl := (finite_Iio n).isClosed_biUnion (f := fun j => base8 '' H j)
    (fun j _ => ((k j).image b).isClosed)
  obtain ⟨s,c,e⟩ := openSigma8 (cl.isOpen_compl.preimage b)
  unfold first8
  rw [← e,inter_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun j => (k n).inter_right (c j).isClosed)

theorem firstChoice8 {H : ℕ → Set Triple8}
    (single : ∀ n, ∀ x ∈ H n, ∀ y ∈ H n, base8 x = base8 y → x.2 = y.2) :
    ∃ (idx : Plane → ℕ) (π : Plane → Plane),
      (∀ n, ∀ z ∈ first8 H n, idx (base8 z) = n ∧ π (base8 z) = z.2) ∧
      (∀ p ∈ ⋃ n, base8 '' H n, ∃ n, p ∈ base8 '' first8 H n) := by
  classical
  have cover : ∀ p ∈ ⋃ n, base8 '' H n, ∃ n, ∃ z ∈ first8 H n, base8 z = p := by
    intro p i
    have e := mem_iUnion.mp i
    obtain ⟨z,m,l⟩ := Nat.find_spec e
    refine ⟨Nat.find e,z,⟨m,?_⟩,l⟩
    intro a
    obtain ⟨j,t,b⟩ := mem_iUnion₂.mp a
    exact Nat.find_min e t (l ▸ b)
  let F (p : Plane) (j : ℕ × Triple8) := j.2 ∈ first8 H j.1 ∧ base8 j.2 = p
  have ex : ∀ p ∈ ⋃ n, base8 '' H n, ∃ j, F p j := by
    intro p i
    obtain ⟨n,z,a,b⟩ := cover p i
    exact ⟨(n,z),a,b⟩
  choose! w hw using ex
  refine ⟨fun p => (w p).1,fun p => (w p).2.2,?_,cover⟩
  intro n z j
  obtain ⟨a,b⟩ := hw (base8 z) (mem_iUnion.mpr ⟨n,z,j.1,rfl⟩)
  dsimp only
  generalize w (base8 z) = y at *
  have l : y.1 = n := by
    apply le_antisymm
    · exact not_lt.mp fun t => a.2 (mem_iUnion₂.mpr ⟨n,t,z,j.1,b.symm⟩)
    · exact not_lt.mp fun t => j.2 (mem_iUnion₂.mpr ⟨y.1,t,y.2,a.1,b⟩)
  exact ⟨l,single n _ (l ▸ a.1) z j.1 b⟩
#print axioms openSigma8
#print axioms firstSigma8
#print axioms firstChoice8
