import GammaGraph
open Set MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey
def firstGamma {n : ℕ} (S : Set Plane) (U : Fin n → Set Plane) (i : Fin n) :=
  (S ∩ U i) \ ⋃ j < i, U j

theorem gammaCover {u : Plane → Plane} {c : ℝ} (hs : ContDiff ℝ ∞ u)
    (N1 : ∀ p, X (jacobian u p) = c → |Y (jacobian u p)| < c)
    (N2 : ∀ p, X (jacobian u p) = c → 0 < ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) :
    let S := cell ∩ {p | X (jacobian u p) = c}
    ∃ (n : ℕ) (U : Fin n → Set Plane) (I : Fin n → Set ℝ)
      (a : Fin n → Fin 2) (σ : Fin n → ℝ → Plane),
      (∀ i, IsOpen (U i) ∧ IsOpen (I i) ∧ MeasurableSet (firstGamma S U i) ∧
        (∀ t ∈ I i, ContDiffAt ℝ 2 (σ i) t ∧ σ i t (a i) = t ∧ X (jacobian u (σ i t)) = c) ∧
        ∀ x ∈ firstGamma S U i, x (a i) ∈ I i ∧ σ i (x (a i)) = x) ∧
      Pairwise (Function.onFun Disjoint (firstGamma S U)) ∧ ⋃ i, firstGamma S U i = S := by
  classical
  intro S
  have k : IsCompact S := compactCell.inter_right
    (isClosed_eq (Xc.comp (jacSmooth (hs.of_le (by simp)))) continuous_const)
  have data (x : S) := gammaGraph (levelSmoothTwo hs
    ((N1 _ x.property.2).trans_eq (Eq.symm x.property.2))) (N2 _ x.property.2)
  choose a σ U I h using data
  obtain ⟨T,v⟩ := k.elim_finite_subcover U (fun x => (h x).1)
    (fun x m => mem_iUnion.mpr ⟨⟨x,m⟩,(h ⟨x,m⟩).2.1⟩)
  let e := (Fintype.equivFin T).symm
  let f := fun i => (e i).val
  let V := U ∘ f
  refine ⟨_,V,I ∘ f,a ∘ f,σ ∘ f,?_,?_,?_⟩
  · intro i
    obtain ⟨o,_,j,b,l⟩ := h (f i)
    refine ⟨o,j,?_,?_,?_⟩
    · exact (k.measurableSet.inter o.measurableSet).diff
        (isOpen_iUnion fun r => isOpen_iUnion fun _ => (h (f r)).1).measurableSet
    · intro t m
      obtain ⟨d,y,w⟩ := b t m
      exact ⟨d,y,w.trans (f i).property.2⟩
    · intro x m
      exact l x m.1.2 (Eq.trans m.1.1.2 (Eq.symm (f i).property.2))
  · intro i j n
    apply disjoint_left.mpr
    intro x m l
    rcases lt_or_gt_of_ne n with r|r
    · exact l.2 (mem_iUnion₂.mpr ⟨i,r,m.1.2⟩)
    · exact m.2 (mem_iUnion₂.mpr ⟨j,r,l.1.2⟩)
  · refine Subset.antisymm ?_ ?_
    · exact iUnion_subset fun _ _ m => m.1.1
    intro x m
    obtain ⟨t,b,y⟩ := mem_iUnion₂.mp (v m)
    obtain ⟨i,r⟩ := e.surjective ⟨t,b⟩
    have j : x ∈ V i := by unfold V f;rw [Function.comp_apply,r];exact y
    let A := Finset.univ.filter fun i => x ∈ V i
    have p : A.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j⟩⟩
    refine mem_iUnion.mpr ⟨A.min' p,⟨m,(Finset.mem_filter.mp (A.min'_mem p)).2⟩,?_⟩
    intro w
    obtain ⟨z,l,g⟩ := mem_iUnion₂.mp w
    exact l.not_ge (A.min'_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩))
#print axioms gammaCover

