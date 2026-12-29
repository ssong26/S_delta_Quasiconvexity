import FLive
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}

theorem compactWinnerSet (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) (e : Facing)
    {S : Set (Plane × Plane)} (k : IsCompact S) :
    MeasurableSet (Prod.fst '' (maxGraph u K c β e ∩ S)) := by
  let D := arcPairs u K c β e ∩ S
  let f := fun z : Plane × Plane => (z.1, dist z.1 z.2 / sliceD u c e z.1 z.2)
  let G := f '' D
  have kg : IsCompact G := by
    apply ((arcCompact hs ha hp hc hk hb e).inter_right k.isClosed).image_of_continuousOn
    intro z m
    have h := hs.continuous
    have b := hs.continuous_fderiv one_ne_zero
    have l := dist_pos.mpr m.1.1.2.2.2.2.1
    have g : dist (u z.1) (u z.2) ≠ 0 :=
      ((mul_pos (by linarith : 0 < c) l).trans_eq (sub_eq_zero.mp m.1.1.2.2.2.2.2)).ne'
    have n := l.ne'
    have a := ((half_pos hb).trans_le (sliceLower hc hb m.1)).ne'
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.prodMk (by fun_prop)
    refine ContinuousAt.div (f := fun x : Plane × Plane => dist x.1 x.2)
      (g := fun x => sliceD u c e x.1 x.2) (by fun_prop) ?_ a
    unfold sliceD rayDir
    fun_prop
  have eq : Prod.fst '' (maxGraph u K c β e ∩ S) =
      (fun p => (p,sliceW u K c β e p)) ⁻¹' G := by
    ext p
    constructor
    · rintro ⟨z,⟨⟨a,b⟩,d⟩,rfl⟩
      exact ⟨z,⟨a,d⟩,Prod.ext rfl b.symm⟩
    · rintro ⟨z,⟨a,b⟩,d⟩
      have l : z.1 = p := congrArg Prod.fst d
      subst p
      exact ⟨z,⟨⟨a,(congrArg Prod.snd d).symm⟩,b⟩,rfl⟩
  rw [eq]
  exact kg.measurableSet.preimage (measurable_id.prodMk (sliceUSC hs ha hp hc hk hb e).measurable)

theorem winnerProjection (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) (e : Facing)
    {S : Set (Plane × Plane)} (k : IsSigmaCompact S) :
    MeasurableSet (Prod.fst '' (maxGraph u K c β e ∩ S)) := by
  obtain ⟨s,h,rfl⟩ := k
  rw [inter_iUnion,image_iUnion]
  exact MeasurableSet.iUnion fun i => compactWinnerSet hs ha hp hc hk hb e (h i)

def through (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) :=
  (Prod.snd '' rawHit u K c (codeAt i)) ∪ ((fun z : Hit => z.2.swap) '' rawHit u K c (codeAt i))
def winningLine (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (e : Facing) (i : ℕ) :=
  Prod.fst '' (maxGraph u K c β e ∩ through u K c i)
def firstLine (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (e : Facing) (i : ℕ) :=
  winningLine u K c β e i \ ⋃ j < i, winningLine u K c β e j

theorem firstLineMeas (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) (e : Facing) (i : ℕ) :
    MeasurableSet (firstLine u K c β e i) := by
  have m (j) : MeasurableSet (winningLine u K c β e j) := by
    have b := isSigmaCompact_univ.of_isClosed_subset (rawClosed hs.continuous hk c (codeAt j)) (subset_univ _)
    unfold winningLine through
    rw [inter_union_distrib_left,image_union]
    exact (winnerProjection hs ha hp hc hk hb e (b.image continuous_snd)).union
      (winnerProjection hs ha hp hc hk hb e (b.image (by fun_prop)))
  exact (m i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => m j)

theorem firstLinePartition (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (e : Facing) (p : Plane) :
    (p ∈ Prod.fst '' arcPairs u K c β e) ↔ ∃! i, p ∈ firstLine u K c β e i := by
  constructor
  · rintro ⟨⟨p,q⟩,m,rfl⟩
    obtain ⟨_,r,k,o,g⟩ := sliceMax hs ha hp hc hk hb m
    have ex : ∃ i, p ∈ winningLine u K c β e i := by
      rcases orientRay (sub_ne_zero.mpr o.2.2.1) with a|a
      · obtain ⟨i,w,d,_⟩ := rationalHitBasic o.1 o.2.1 o.2.2.2.1 a
        exact ⟨i,(p,r),⟨⟨k,g⟩,Or.inl ⟨(w,p,r),d,rfl⟩⟩,rfl⟩
      rw [neg_sub] at a
      obtain ⟨i,w,d,_⟩ := rationalHitBasic o.2.1 o.1
        (show slack u c r p = 0 by simpa only [slack,dist_comm] using o.2.2.2.1) a
      exact ⟨i,(p,r),⟨⟨k,g⟩,Or.inr ⟨(w,r,p),d,rfl⟩⟩,rfl⟩
    classical
    refine ⟨Nat.find ex,⟨Nat.find_spec ex,?_⟩,?_⟩
    · intro h
      obtain ⟨j,l,t⟩ := mem_iUnion₂.mp h
      exact Nat.find_min ex l t
    · intro y hy
      exact le_antisymm (not_lt.mp fun a => hy.2 (mem_iUnion₂.mpr ⟨_,a,Nat.find_spec ex⟩))
        (Nat.find_min' ex hy.1)
  · rintro ⟨i,h,_⟩
    obtain ⟨z,⟨⟨a,_⟩,_⟩,b⟩ := h.1
    exact ⟨z,a,b⟩
#print axioms compactWinnerSet
#print axioms winnerProjection
#print axioms firstLineMeas
#print axioms firstLinePartition


