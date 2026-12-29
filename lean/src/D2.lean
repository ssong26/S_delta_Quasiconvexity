import D1
open Set
noncomputable section
namespace Morrey
theorem onePoint {ι : Type} (X Y : ι → Plane) (x : Plane)
    (hl : ∀ i j, dist (Y i) (Y j) ≤ dist (X i) (X j)) :
    ∃ y : Plane, ∀ i, dist y (Y i) ≤ dist x (X i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0,fun i => isEmptyElim i⟩
  | inr h =>
    let i₀ := Classical.choice h
    let C := fun i => Metric.closedBall (Y i) (dist x (X i))
    have compact : IsCompact (C i₀) := isCompact_closedBall _ _
    have fin (s : Finset ι) : (C i₀ ∩ ⋂ i ∈ s, C i).Nonempty := by
      let t := insert i₀ s
      obtain ⟨y,hy⟩ := finitePoint (fun i : ↥t => X i) (fun i => Y i) x (fun i j => hl _ _)
      refine ⟨y,hy ⟨i₀,Finset.mem_insert_self _ _⟩,?_⟩
      exact mem_iInter₂.mpr (fun i hi => hy ⟨i,Finset.mem_insert_of_mem hi⟩)
    obtain ⟨y,_,hy⟩ := compact.inter_iInter_nonempty C (fun i => Metric.isClosed_closedBall) fin
    exact ⟨y,fun i => mem_iInter.mp hy i⟩
theorem onePointC {ι : Type} (X Y : ι → Plane) (x : Plane) (c : ℝ) (hc : 0 ≤ c)
    (hl : ∀ i j, dist (Y i) (Y j) ≤ c * dist (X i) (X j)) :
    ∃ y : Plane, ∀ i, dist y (Y i) ≤ c * dist x (X i) := by
  have eq (z w : Plane) : dist (c • z) (c • w) = c * dist z w := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hc,dist_eq_norm]
  obtain ⟨y,hy⟩ := onePoint (fun i => c • X i) Y (c • x) (fun i j => by rw [eq]; exact hl i j)
  exact ⟨y,fun i => (hy i).trans_eq (eq x (X i))⟩

def compatible (T : AddSubgroup Plane) (A : Plane →ₗ[ℝ] Plane) (c : NNReal)
    (s : Set (Plane × Plane)) : Prop :=
  (∀ a ∈ s, ∀ b ∈ s, dist a.2 b.2 ≤ c * dist a.1 b.1) ∧
  ∀ a ∈ s, ∀ t ∈ T, (a.1+t,a.2+A t) ∈ s

theorem orbitFull (T : AddSubgroup Plane) (A : Plane →ₗ[ℝ] Plane) (c : NNReal)
    (hA : LipschitzWith c A) (r : Set (Plane × Plane)) (hr : compatible T A c r)
    (m : Maximal (compatible T A c) r) (x : Plane) : ∃ y, (x,y) ∈ r := by
    obtain ⟨y,hy⟩ := onePointC (fun a : ↥r => a.val.1) (fun a => a.val.2) x c c.coe_nonneg
      (fun a b => hr.1 _ a.property _ b.property)
    let O : Set (Plane × Plane) := (fun t => (x+t,y+A t)) '' (T : Set Plane)
    have cross (a : Plane × Plane) (ha : a ∈ r) (t : Plane) (ht : t ∈ T) :
        dist (y+A t) a.2 ≤ c * dist (x+t) a.1 := by
      have e := hy ⟨_,hr.2 a ha (-t) (T.neg_mem ht)⟩
      dsimp only at e
      rw [← dist_add_right (y+A t) a.2 (-(A t)),← dist_add_right (x+t) a.1 (-t),
        add_neg_cancel_right,add_neg_cancel_right]
      rw [map_neg] at e
      exact e
    have he : compatible T A c (r ∪ O) := by
      constructor
      · rintro a (ha|⟨t,ht,rfl⟩) b (hb|⟨u,hu,rfl⟩)
        · exact hr.1 _ ha _ hb
        · rw [dist_comm,dist_comm a.1];exact cross a ha u hu
        · exact cross b hb t ht
        · dsimp only
          rw [dist_add_left,dist_add_left]
          exact hA.dist_le_mul t u
      · rintro a (ha|⟨t,ht,rfl⟩) u hu
        · exact Or.inl (hr.2 _ ha u hu)
        · exact Or.inr ⟨t+u,T.add_mem ht hu,by simp [map_add,add_assoc]⟩
    refine ⟨y,?_⟩
    rw [m.eq_of_subset (t := r ∪ O) he subset_union_left]
    exact Or.inr ⟨0,T.zero_mem,by simp⟩
#print axioms orbitFull

theorem graphChains (T : AddSubgroup Plane) (A : Plane →ₗ[ℝ] Plane) (c : NNReal) :
    let S := {r | compatible T A c r}
    ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ r ∈ S, ∀ u ∈ C, u ⊆ r := by
    intro S C hC chain _
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun u hu => subset_sUnion_of_mem hu⟩
    · intro a ha b hb
      obtain ⟨u,hu,au⟩ := mem_sUnion.mp ha
      obtain ⟨v,hv,bv⟩ := mem_sUnion.mp hb
      obtain ⟨w,hw,uw,vw⟩ := chain.directedOn u hu v hv
      exact (hC hw).1 a (uw au) b (vw bv)
    · intro a ha t ht
      obtain ⟨u,hu,au⟩ := mem_sUnion.mp ha
      exact mem_sUnion.mpr ⟨u,hu,(hC hu).2 a au t ht⟩
#print axioms graphChains

theorem extendGraph (T : AddSubgroup Plane) (A : Plane →ₗ[ℝ] Plane) (c : NNReal)
    (hA : LipschitzWith c A) (s : Set (Plane × Plane)) (hs : compatible T A c s) :
    ∃ v : Plane → Plane, LipschitzWith c v ∧ (∀ a ∈ s, v a.1 = a.2) ∧
      ∀ x, ∀ t ∈ T, v (x+t) = v x + A t := by
  let S := {r | compatible T A c r}
  have chains := graphChains T A c
  obtain ⟨r,sr,m⟩ := zorn_subset_nonempty S chains s hs
  change Maximal (compatible T A c) r at m
  have hr : compatible T A c r := m.prop
  have full (x : Plane) : ∃ y, (x,y) ∈ r := by
    exact orbitFull T A c hA r hr m x
  let v : Plane → Plane := fun x => Classical.choose (full x)
  have hv (x : Plane) : (x,v x) ∈ r := Classical.choose_spec (full x)
  have eq (a : Plane × Plane) (ha : a ∈ r) : v a.1 = a.2 := by
    have h := hr.1 _ (hv a.1) a ha
    change dist (v a.1) a.2 ≤ (c : ℝ) * dist a.1 a.1 at h
    rw [dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  refine ⟨v,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact hr.1 (x,v x) (hv x) (y,v y) (hv y)
  · exact fun a ha => eq a (sr ha)
  · exact fun x t ht => eq (x+t,v x+A t) (hr.2 (x,v x) (hv x) t ht)

theorem kirszbraunPlane {K : Set Plane} {u : Plane → Plane} {c : NNReal}
    (hl : LipschitzOnWith c u K) :
    ∃ v : Plane → Plane, LipschitzWith c v ∧ EqOn v u K := by
  let s := (fun x => (x,u x)) '' K
  have hs : compatible ⊥ 0 c s := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩;exact hl.dist_le_mul x hx y hy
    · intro a ha t ht
      have e : t = 0 := ht
      simpa [e] using ha
  have hz : LipschitzWith c (⇑(0 : Plane →ₗ[ℝ] Plane)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y; simp; positivity
  obtain ⟨v,hv,he,_⟩ := extendGraph _ _ _ hz s hs
  exact ⟨v,hv,fun x hx => he (x,u x) ⟨x,hx,rfl⟩⟩
#print axioms onePoint
#print axioms onePointC
#print axioms extendGraph
#print axioms kirszbraunPlane




