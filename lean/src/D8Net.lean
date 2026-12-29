import D8Pack
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem spatialNet8 {S : Set Plane} (sub : S ⊆ cell) {d : ℝ} (hd : 0 < d) :
    ∃ I : Finset Plane, (↑I : Set Plane) ⊆ S ∧
      (↑I : Set Plane).PairwiseDisjoint (fun p => closedBall p d) ∧
      S ⊆ ⋃ p ∈ I, closedBall p (2*d) := by
  classical
  let F := {T : Set Plane | T ⊆ S ∧ T.PairwiseDisjoint (fun p => closedBall p d)}
  have chain : ∀ C ⊆ F, IsChain (· ⊆ ·) C → C.Nonempty → ∃ T ∈ F, ∀ U ∈ C, U ⊆ T := by
    intro C h g _
    refine ⟨⋃₀ C,⟨sUnion_subset (fun _ i => (h i).1),?_⟩,fun _ i => subset_sUnion_of_mem i⟩
    intro x i y j n
    obtain ⟨U,u,a⟩ := mem_sUnion.mp i
    obtain ⟨V,v,b⟩ := mem_sUnion.mp j
    obtain ⟨W,w,l,r⟩ := g.directedOn U u V v
    exact (h w).2 (l a) (r b) n
  obtain ⟨T,_,m⟩ := zorn_subset_nonempty F chain ∅ (by simp [F])
  have t : T ∈ F := m.prop
  obtain ⟨U,_,fin,cov⟩ := compactCell.finite_cover_balls hd
  have sel : ∀ x ∈ T, ∃ y ∈ U, y ∈ closedBall x d := by
    intro x i
    obtain ⟨y,j,k⟩ := mem_iUnion₂.mp (cov (sub (t.1 i)))
    exact ⟨y,j,by rw [mem_closedBall,dist_comm];exact (mem_ball.mp k).le⟩
  choose! f a b using sel
  have inj : InjOn f T := by
    intro x i y j e
    by_contra n
    exact disjoint_left.mp (t.2 i j n) (b x i) (e.symm ▸ b y j)
  have ft : T.Finite := by
    letI : Finite U := fin
    exact Finite.of_injective (fun x : T => (⟨f x,a x x.property⟩ : U))
      (fun x y e => Subtype.ext (inj x.property y.property (congrArg Subtype.val e)))
  refine ⟨ft.toFinset,by simpa using t.1,by simpa using t.2,?_⟩
  intro x i
  by_contra out
  have far : ∀ y ∈ T, Disjoint (closedBall x d) (closedBall y d) := by
    intro y j
    apply disjoint_left.mpr
    intro z l r
    apply out
    refine mem_iUnion₂.mpr ⟨y,ft.mem_toFinset.mpr j,mem_closedBall.mpr ?_⟩
    have w := mem_closedBall.mp l
    rw [dist_comm] at w
    linarith [dist_triangle x z y,mem_closedBall.mp r]
  have u : insert x T ∈ F := by
    refine ⟨insert_subset i t.1,?_⟩
    intro y j z l n
    rcases j with rfl|j <;> rcases l with rfl|l
    · exact (n rfl).elim
    · exact far z l
    · exact (far y j).symm
    · exact t.2 j l n
  have v := m.le_of_ge u (subset_insert x T)
  exact out (mem_iUnion₂.mpr ⟨x,ft.mem_toFinset.mpr (v (mem_insert _ _)),
    mem_closedBall_self (by positivity)⟩)
#print axioms spatialNet8
