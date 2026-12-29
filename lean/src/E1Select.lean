import E1Nets
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem assemble8 (I : ℕ → Finset Plane) (ne : ∀ i, (I i).Nonempty)
    (T : ℕ → ℕ → Plane → Bool → Set Triple8) (S : Set Plane)
    (k : ∀ i j e o, IsSigmaCompact (T i j e o))
    (single : ∀ i j, ∀ e ∈ I i, ∀ o, ∀ x ∈ T i j e o, ∀ y ∈ T i j e o,
      base8 x = base8 y → x.2 = y.2)
    (cov : ∀ p ∈ S, ∃ i j, ∃ e ∈ I i, ∃ o q s, ((p,q),s) ∈ T i j e o) :
    ∃ (π : Plane → Plane) (side : Plane → Bool) (axis : Plane → Plane)
      (P : ℕ → ℕ → Set (Plane × Plane)),
      (∀ i j, IsSigmaCompact (P i j)) ∧
      (∀ i j o, IsSigmaCompact {s | (i,j) ∈ hits8 P π side o s}) ∧
      (∀ p ∈ S, ∃ i j q, (p,q) ∈ P i j) ∧
      ∀ i j, ∀ z ∈ P i j, axis z.1 ∈ I i ∧ (z,π z.1) ∈ T i j (axis z.1) (side z.1) := by
  classical
  let J := (Σ i, ↥(I i)) × ℕ × Bool
  let Z := fun t : J => T t.1.1 t.2.1 t.1.2.val t.2.2
  have ks : ∀ t : J, IsSigmaCompact (Z t) := fun t => k _ _ _ _
  choose F c r using ks
  obtain ⟨e₀,h₀⟩ := ne 0
  letI : Nonempty J := ⟨(⟨0,⟨e₀,h₀⟩⟩,0,false)⟩
  obtain ⟨f,onto⟩ := exists_surjective_nat (J × ℕ)
  let H := fun n => F (f n).1 (f n).2
  let b := fun n => ((f n).1.1.1,(f n).1.2.1)
  let e := fun n => (f n).1.1.2.val
  let o := fun n => (f n).1.2.2
  have m (n) : H n ⊆ T (b n).1 (b n).2 (e n) (o n) := by
    change F _ _ ⊆ Z (f n).1
    rw [← r]
    exact subset_iUnion _ _
  have h (n) : IsCompact (H n) := c _ _
  have u (n) : e n ∈ I (b n).1 := (f n).1.1.2.property
  obtain ⟨idx,π,sel,cover⟩ := firstChoice8 (H := H) (fun n x i y j =>
    single _ _ _ (u n) (o n) x (m n i) y (m n j))
  refine ⟨π,o ∘ idx,e ∘ idx,pieces8 H b,piecesSigma8 h b,?_,?_,?_⟩
  · intro i j a
    exact hitsSigma8 h b o (fun n z l =>
      ⟨(sel n z l).2,congrArg o (sel n z l).1⟩) i j a
  · intro p l
    obtain ⟨i,j,v,a,d,q,s,y⟩ := cov p l
    let t : J := (⟨i,⟨v,a⟩⟩,j,d)
    have z : ((p,q),s) ∈ Z t := y
    rw [← r] at z
    obtain ⟨k,l⟩ := mem_iUnion.mp z
    obtain ⟨n,g⟩ := onto (t,k)
    have v : ((p,q),s) ∈ H n := by unfold H;rw [g];exact l
    obtain ⟨n,x,j,l⟩ := cover p (mem_iUnion.mpr ⟨n,_,v,rfl⟩)
    refine ⟨(b n).1,(b n).2,x.1.2,mem_iUnion₂.mpr ⟨n,rfl,x,j,?_⟩⟩
    exact Prod.ext l rfl
  · intro i j z l
    obtain ⟨n,a,x,t,rfl⟩ := mem_iUnion₂.mp l
    change b n = (i,j) at a
    change e (idx (base8 x)) ∈ I i ∧ (x.1,π (base8 x)) ∈ T i j (e (idx (base8 x))) (o (idx (base8 x)))
    rw [(sel n x t).1,(sel n x t).2]
    have v := m n t.1
    have w := u n
    rw [a] at v w
    exact ⟨w,v⟩
#print axioms assemble8
