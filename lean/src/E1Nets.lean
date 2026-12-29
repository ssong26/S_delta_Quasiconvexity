import E1Candidates
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem compactNet8 {S : Set Plane} (sub : IsCompact S) {d : ℝ} (hd : 0 < d) :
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
  obtain ⟨U,_,fin,cov⟩ := sub.finite_cover_balls hd
  have sel : ∀ x ∈ T, ∃ y ∈ U, y ∈ closedBall x d := by
    intro x i
    obtain ⟨y,j,k⟩ := mem_iUnion₂.mp (cov (t.1 i))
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
#print axioms compactNet8


theorem binExists8 {x : ℝ} (h : 0 < x) (l : x ≤ 1) : ∃ i, x ∈ bin8 i := by
  have ex : ∃ j, dy8 j < x := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds h)).exists
  have a := Nat.find_spec ex
  have b : Nat.find ex ≠ 0 := by
    intro e
    rw [e] at a
    exact (not_lt.mpr l) (by simpa [dy8] using a)
  refine ⟨Nat.find ex-1,?_,le_of_not_gt (Nat.find_min ex (by omega))⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]

theorem nets8 {η : ℝ} (h : 0 < η) :
    ∃ I : ℕ → Finset Plane, ∀ i,
      (∀ e ∈ I i, ‖e‖ = 1) ∧ (I i).Nonempty ∧
      (↑(I i) : Set Plane).PairwiseDisjoint (fun e => closedBall e (η*Real.sqrt (dy8 i)/2)) ∧
      ∀ v : Plane, ‖v‖ = 1 → ∃ e ∈ I i, dist e v ≤ η*Real.sqrt (dy8 i) := by
  have pos (i) : 0 < η*Real.sqrt (dy8 i)/2 := by unfold dy8;positivity
  choose I a b c using fun i => compactNet8 (isCompact_sphere (0:Plane) 1) (pos i)
  refine ⟨I,?_⟩
  intro i
  have u (v : Plane) (n : ‖v‖ = 1) : ∃ e ∈ I i, dist e v ≤ η*Real.sqrt (dy8 i) := by
    obtain ⟨e,j,l⟩ := mem_iUnion₂.mp (c i (mem_sphere_zero_iff_norm.mpr n))
    exact ⟨e,j,by rw [dist_comm];linarith [mem_closedBall.mp l]⟩
  obtain ⟨e,j,_⟩ := u e0 (by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,nsq];simp [e0,pair])
  exact ⟨fun _ m => mem_sphere_zero_iff_norm.mp (a i m),⟨e,j⟩,b i,u⟩
#print axioms binExists8
#print axioms nets8
