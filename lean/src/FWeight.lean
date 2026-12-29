import FArc
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {A : Mat} {c β : ℝ} {e : Facing}

def arcGraph (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (e : Facing) :=
  (fun z : Plane × Plane => (z.1,dist z.1 z.2 / sliceD u c e z.1 z.2)) '' arcPairs u K c β e

def sliceW (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (e : Facing) :=
  peak (arcGraph u K c β e)

theorem arcCompact (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) (e : Facing) :
    IsCompact (arcPairs u K c β e) := by
  have k := pairsCompact hs ha hp hc hk hb
  have d : ContinuousOn (fun z : Plane × Plane => rayDir z.1 z.2) (farPairs u K c β) := by
    intro z hz
    have l := (dist_pos.mpr hz.2.2.2.2.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold rayDir
    fun_prop
  exact k.of_isClosed_subset (d.preimage_isClosed_of_isClosed k.isClosed isClosed_closedBall)
    inter_subset_left

theorem arcWeight (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) (e : Facing) :
    IsCompact (arcGraph u K c β e) ∧ (∀ z ∈ arcGraph u K c β e, 0 ≤ z.2) := by
  constructor
  · apply (arcCompact hs ha hp hc hk hb e).image_of_continuousOn
    intro z m
    have h := hs.continuous
    have b := hs.continuous_fderiv one_ne_zero
    have l := (dist_pos.mpr m.1.2.2.2.2.1)
    have g : dist (u z.1) (u z.2) ≠ 0 :=
      ((mul_pos (by linarith : 0 < c) l).trans_eq (sub_eq_zero.mp m.1.2.2.2.2.2)).ne'
    have n := l.ne'
    have a := ((half_pos hb).trans_le (sliceLower hc hb m)).ne'
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.prodMk (by fun_prop)
    refine ContinuousAt.div (f := fun x : Plane × Plane => dist x.1 x.2) (g := fun x => sliceD u c e x.1 x.2) (by fun_prop) ?_ a
    unfold sliceD rayDir
    fun_prop
  · rintro _ ⟨z,m,rfl⟩
    exact div_nonneg dist_nonneg ((half_pos hb).le.trans (sliceLower hc hb m))

theorem sliceUSC (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) (e : Facing) :
    UpperSemicontinuous (sliceW u K c β e) :=
  peakUSC (arcWeight hs ha hp hc hk hb e).1 (arcWeight hs ha hp hc hk hb e).2

theorem sliceMax (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) {p q : Plane}
    (m : (p,q) ∈ arcPairs u K c β e) :
    dist p q / sliceD u c e p q ≤ sliceW u K c β e p ∧
    ∃ r, (p,r) ∈ arcPairs u K c β e ∧ outerPair u K c p r ∧
      sliceW u K c β e p = dist p r / sliceD u c e p r := by
  have a := peakAt (arcWeight hs ha hp hc hk.1 hb e).1
    (show p ∈ Prod.fst '' arcGraph u K c β e from ⟨_,⟨(p,q),m,rfl⟩,rfl⟩)
  refine ⟨a.2 _ ⟨(p,q),m,rfl⟩,?_⟩
  obtain ⟨⟨x,r⟩,h,d⟩ := a.1
  have i : x = p := congrArg Prod.fst d
  subst x
  have f : dist p r / sliceD u c e p r = sliceW u K c β e p := congrArg Prod.snd d
  obtain ⟨⟨_,mp,mr,_,n,s⟩,b⟩ := h
  refine ⟨r,⟨⟨m.1.1,mp,mr,m.1.2.2.2.1,n,s⟩,b⟩,⟨mp,mr,n,s,?_⟩,f.symm⟩
  intro y my sy eq
  have ny : p ≠ y := by
    intro k
    have t := rayUnit n
    rw [← eq,k] at t
    simp [rayDir] at t
  have j : (p,y) ∈ arcPairs u K c β e :=
    ⟨⟨m.1.1,mp,my,m.1.2.2.2.1,ny,sy⟩,show rayDir p y ∈ _ from eq.symm ▸
      (show rayDir p r ∈ closedBall (e.1 : Plane) (min e.2 (β/(4*c))) from b)⟩
  have l : dist p y / sliceD u c e p y ≤ dist p r / sliceD u c e p r :=
    (a.2 _ ⟨(p,y),j,rfl⟩).trans_eq f.symm
  have g : sliceD u c e p y = sliceD u c e p r := by
    rw [sliceFormula hs c e ny,sliceFormula hs c e n,
      sameSupportGradient hs (by linarith) hk my mr ny n sy s eq]
  rw [← g] at l
  exact (div_le_div_iff_of_pos_right ((half_pos hb).trans_le (sliceLower hc hb j))).mp l

#print axioms arcCompact
#print axioms arcWeight
#print axioms sliceUSC
#print axioms sliceMax


