import FWeight
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
abbrev Patch := Facing × TopologicalSpace.Compacts Plane
def crossCoord (e : Facing) (p : Plane) := (e.1 : Plane) 0*p 1 - (e.1 : Plane) 1*p 0
def fromLine (e : Facing) (z r : ℝ) : Plane :=
  pair ((e.1 : Plane) 0*r-(e.1 : Plane) 1*z) ((e.1 : Plane) 1*r+(e.1 : Plane) 0*z)

theorem coordUnit (e : Facing) : (e.1 : Plane) 0*(e.1 : Plane) 0 + (e.1 : Plane) 1*(e.1 : Plane) 1 = 1 := by
  rw [← dot,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp e.1.property,one_pow]
theorem crossFrom (e : Facing) (z r : ℝ) : crossCoord e (fromLine e z r) = z := by
  simp [crossCoord,fromLine,pair]
  linarith [congrArg (fun x : ℝ => x*z) (coordUnit e)]
theorem fromCross (e : Facing) (p : Plane) : fromLine e (crossCoord e p) ⟪(e.1 : Plane),p⟫ = p := by
  ext i
  fin_cases i <;> simp [crossCoord,fromLine,pair,dot] <;>
    linarith [congrArg (fun x : ℝ => x*p 0) (coordUnit e),congrArg (fun x : ℝ => x*p 1) (coordUnit e)]

def footGraph (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (j : Patch) :=
  (fun p => (crossCoord j.1 p,Real.exp (-⟪(j.1.1 : Plane),p⟫))) ''
    ((Prod.fst '' arcPairs u K c β j.1) ∩ (j.2 : Set Plane))
def footPoint (e : Facing) (G : Set (ℝ × ℝ)) (z : ℝ) :=
  fromLine e z (-Real.log (peak G z))
def sliceMeasure (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (j : Patch) : Measure Plane :=
  let G := footGraph u K c β j
  (volume.restrict (Prod.fst '' G)).map (footPoint j.1 G)

variable {u : Plane → Plane} {K : Set Plane} {A : Mat} {c β : ℝ}
theorem footCompact (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) (j : Patch) :
    IsCompact (footGraph u K c β j) := by
  exact (((arcCompact hs ha hp hc hk hb j.1).image continuous_fst).inter_right
    j.2.isCompact.isClosed).image (by unfold crossCoord;fun_prop)

theorem footMeas {j : Patch} (k : IsCompact (footGraph u K c β j)) :
    Measurable (footPoint j.1 (footGraph u K c β j)) := by
  have a := (peakUSC k (by rintro _ ⟨p,_,rfl⟩;exact (Real.exp_pos _).le)).measurable
  have f : Continuous (fun x : ℝ × ℝ => fromLine j.1 x.1 x.2) := by
    unfold fromLine pair
    fun_prop
  exact f.measurable.comp (measurable_id.prodMk (Real.measurable_log.comp a).neg)

theorem footOn {j : Patch} (k : IsCompact (footGraph u K c β j))
    {z : ℝ} (h : z ∈ Prod.fst '' footGraph u K c β j) :
    let p := footPoint j.1 (footGraph u K c β j) z
    p ∈ Prod.fst '' arcPairs u K c β j.1 ∧ p ∈ (j.2 : Set Plane) ∧
    ∀ y ∈ Prod.fst '' arcPairs u K c β j.1, y ∈ (j.2 : Set Plane) →
      crossCoord j.1 y = z → ⟪(j.1.1 : Plane),p⟫ ≤ ⟪(j.1.1 : Plane),y⟫ := by
  obtain ⟨a,b⟩ := peakAt k h
  obtain ⟨p,⟨m,l⟩,d⟩ := a
  have w : crossCoord j.1 p = z := congrArg Prod.fst d
  have t : Real.exp (-⟪(j.1.1 : Plane),p⟫) = peak (footGraph u K c β j) z := congrArg Prod.snd d
  have e : footPoint j.1 (footGraph u K c β j) z = p := by
    rw [footPoint,← t,Real.log_exp,neg_neg,← w,fromCross]
  dsimp only
  rw [e]
  refine ⟨m,l,fun y my ly r => ?_⟩
  apply neg_le_neg_iff.mp
  apply Real.exp_le_exp.mp
  rw [t]
  exact b _ ⟨y,⟨my,ly⟩,Prod.ext r rfl⟩

theorem sliceFinite {j : Patch} (k : IsCompact (footGraph u K c β j)) :
    IsFiniteMeasure (sliceMeasure u K c β j) ∧ NullSingletonClass (sliceMeasure u K c β j) := by
  let G := footGraph u K c β j
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Prod.fst '' G)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact (k.image continuous_fst).measure_lt_top⟩
  change IsFiniteMeasure (((volume : Measure ℝ).restrict (Prod.fst '' G)).map (footPoint j.1 G)) ∧ _
  refine ⟨inferInstance,⟨fun p => ?_⟩⟩
  unfold sliceMeasure
  rw [Measure.map_apply (footMeas k) (measurableSet_singleton p)]
  apply measure_mono_null _ (measure_singleton (crossCoord j.1 p))
  intro z hz
  change footPoint j.1 G z = p at hz
  rw [← hz]
  exact (crossFrom j.1 z _).symm

#print axioms coordUnit
#print axioms crossFrom
#print axioms fromCross
#print axioms footCompact
#print axioms footMeas
#print axioms footOn
#print axioms sliceFinite

theorem sliceIntegrable (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (j : Patch)
    {g : Plane → ℝ} (hg : Continuous g) :
    Integrable (fun x => sliceW u K c β j.1 x * g x) (sliceMeasure u K c β j) := by
  let _ := (sliceFinite (footCompact hs ha hp hc hk.1 hb j)).1
  have m := (sliceUSC hs ha hp hc hk.1 hb j.1).measurable
  obtain ⟨M,b⟩ := (arcWeight hs ha hp hc hk.1 hb j.1).1.exists_bound_of_continuousOn
    (continuous_snd.continuousOn)
  obtain ⟨C,d⟩ := compactCell.exists_bound_of_continuousOn hg.continuousOn
  apply (integrable_const (μ := sliceMeasure u K c β j) (|M| *|C|)).mono'
    (m.mul hg.measurable).aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  rw [Pi.mul_apply]
  by_cases h : p ∈ Prod.fst '' arcGraph u K c β j.1
  · have l := (peakAt (arcWeight hs ha hp hc hk.1 hb j.1).1 h).1
    obtain ⟨z,mz,e⟩ := l
    have e₁ : z.1 = p := congrArg Prod.fst e
    rw [norm_mul]
    exact mul_le_mul ((b _ ⟨z,mz,e⟩).trans (le_abs_self _))
      ((d p (e₁ ▸ mz.1.1)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  · rw [sliceW,peakEmpty h,zero_mul,norm_zero]
    positivity
#print axioms sliceIntegrable



