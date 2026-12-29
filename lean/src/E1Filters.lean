import E1Root
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem sigmaLE8 {X : Type} [MetricSpace X] {T : Set X} (k : IsSigmaCompact T)
    {f g : X → ℝ} (a : ContinuousOn f T) (b : ContinuousOn g T) :
    IsSigmaCompact {x ∈ T | f x ≤ g x} := by
  obtain ⟨s,c,e⟩ := k
  have l (i) : s i ⊆ T := e ▸ subset_iUnion s i
  have eq : {x ∈ T | f x ≤ g x} = ⋃ i, {x ∈ s i | f x ≤ g x} := by
    rw [← e];ext;simp
  rw [eq]
  exact isSigmaCompact_iUnion_of_isCompact _ fun i =>
    (c i).of_isClosed_subset ((c i).isClosed.isClosed_le (a.mono (l i)) (b.mono (l i)))
      (fun _ j => j.1)

theorem sigmaLT8 {X : Type} [MetricSpace X] {T : Set X} (k : IsSigmaCompact T)
    {f g : X → ℝ} (a : ContinuousOn f T) (b : ContinuousOn g T) :
    IsSigmaCompact {x ∈ T | f x < g x} := by
  have eq : {x ∈ T | f x < g x} =
      ⋃ q : ℚ, {x ∈ {x ∈ T | f x ≤ (q:ℝ)} | (q:ℝ) < g x} := by
    ext x
    constructor
    · rintro ⟨j,l⟩
      obtain ⟨q,u,v⟩ := exists_rat_btwn l
      exact mem_iUnion.mpr ⟨q,⟨j,u.le⟩,v⟩
    · intro m
      obtain ⟨q,⟨j,l⟩,r⟩ := mem_iUnion.mp m
      exact ⟨j,l.trans_lt r⟩
  rw [eq]
  apply isSigmaCompact_iUnion
  intro q
  have eq' : {x ∈ {x ∈ T | f x ≤ (q:ℝ)} | (q:ℝ) < g x} =
      ⋃ r ∈ {r : ℚ | q < r}, {x ∈ {x ∈ T | f x ≤ (q:ℝ)} | (r:ℝ) ≤ g x} := by
    ext x
    constructor
    · rintro ⟨j,l⟩
      obtain ⟨r,u,v⟩ := exists_rat_btwn l
      exact mem_iUnion₂.mpr ⟨r,show q < r by exact_mod_cast u,j,v.le⟩
    · intro m
      obtain ⟨r,l,j,h⟩ := mem_iUnion₂.mp m
      exact ⟨j,lt_of_lt_of_le (by exact_mod_cast (show q < r from l)) h⟩
  rw [eq']
  exact isSigmaCompact_biUnion (to_countable _) (fun r _ =>
    sigmaLE8 (sigmaLE8 k a continuousOn_const) continuousOn_const (b.mono fun _ i => i.1))

theorem sigmaOpen8 {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
    {S T : Set X} (k : IsSigmaCompact S) (h : IsOpen T) : IsSigmaCompact (S ∩ T) := by
  obtain ⟨s,c,e⟩ := k
  obtain ⟨t,d,l⟩ := openSigma8 h
  rw [← e,← l,iUnion_inter]
  apply isSigmaCompact_iUnion
  intro i
  rw [inter_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun j => (c i).inter_right (d j).isClosed)
#print axioms sigmaLE8
#print axioms sigmaLT8
#print axioms sigmaOpen8
