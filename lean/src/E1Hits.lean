import E1First
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def pieces8 (H : ℕ → Set Triple8) (b : ℕ → ℕ × ℕ) (i j : ℕ) :=
  ⋃ n ∈ {n | b n = (i,j)}, Prod.fst '' first8 H n

theorem piecesSigma8 {H : ℕ → Set Triple8} (k : ∀ n, IsCompact (H n))
    (b : ℕ → ℕ × ℕ) (i j : ℕ) : IsSigmaCompact (pieces8 H b i j) :=
  isSigmaCompact_biUnion (to_countable _) (fun n _ => (firstSigma8 k n).image continuous_fst)

theorem hitsSigma8 {H : ℕ → Set Triple8} (k : ∀ n, IsCompact (H n))
    (b : ℕ → ℕ × ℕ) (o : ℕ → Bool) {π : Plane → Plane} {side : Plane → Bool}
    (sel : ∀ n, ∀ z ∈ first8 H n, π (base8 z) = z.2 ∧ side (base8 z) = o n)
    (i j : ℕ) (a : Bool) :
    IsSigmaCompact {s | (i,j) ∈ hits8 (pieces8 H b) π side a s} := by
  let J := {n | b n = (i,j) ∧ o n = a}
  have eq : {s | (i,j) ∈ hits8 (pieces8 H b) π side a s} =
      ⋃ n ∈ J, Prod.snd '' first8 H n := by
    ext s
    constructor
    · rintro ⟨z,m,e,f⟩
      obtain ⟨n,l,x,h,rfl⟩ := mem_iUnion₂.mp m
      obtain ⟨u,v⟩ := sel n x h
      exact mem_iUnion₂.mpr ⟨n,⟨l,v.symm.trans f⟩,x,h,u.symm.trans e⟩
    · intro m
      obtain ⟨n,l,x,h,rfl⟩ := mem_iUnion₂.mp m
      obtain ⟨u,v⟩ := sel n x h
      exact ⟨x.1,mem_iUnion₂.mpr ⟨n,l.1,x,h,rfl⟩,u,v.trans l.2⟩
  rw [eq]
  exact isSigmaCompact_biUnion (to_countable _) (fun n _ => (firstSigma8 k n).image continuous_snd)
#print axioms piecesSigma8
#print axioms hitsSigma8
