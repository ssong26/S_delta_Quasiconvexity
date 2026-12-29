import FTrace
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat} {k : NNReal}
def fullStrip (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) :=
  stripBase u K c i ∩ {x | DifferentiableAt ℝ (extStrip u K c i) x}

set_option maxHeartbeats 1200000 in
theorem stripAvoid (hu : LipschitzWith k u) (hp : AffPer A u) (ha : X A ≤ 1)
    (hk : allowed u c K) (hc : 1 < c) (hv : LipschitzWith c.toNNReal v)
    (per : AffPer A v) (eq : EqOn v u K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (levelNull : volume {p : Plane | X (jacobian u p) = c} = 0) :
    ∀ᵐ z ∂volume, ∀ i, z ∈ extStrip u K c i '' fullStrip u K c i → z ∉ K := by
  have g : ∀ᵐ z ∂μ, z ∈ K → ∃ a < c, ∀ y, dist (v z) (v y) ≤ a * dist z y := by
    have l : ∀ᵐ z ∂volume, X (jacobian u z) ≠ c := ae_iff.mpr (by simpa using levelNull)
    filter_upwards [jacAgree hu hv,ae_restrict_of_ae l,
      ae_restrict_of_ae (hv.ae_differentiableAt (μ := volume))] with z h n d m
    exact strictMargin hv ha per hc d (by rw [h (eq m)];exact lt_of_le_of_ne (reg z m) n)
  filter_upwards [(ae_restrict_iff' compactCell.measurableSet).mp g] with z h
  rintro i ⟨x,hx,rfl⟩ m
  have cp : 0 < c := by linarith
  rw [(axisExtend hu.continuous hp hk hv cp eq i).2 hx.1] at h m
  obtain ⟨a,ac,b⟩ := h (fun j => Ico_subset_Icc_self ((tileUnique _).1 j)) m
  obtain ⟨o,_,_,s⟩ := rawInfo hx.1
  let p := (endsAt u K c i (x 0)).1
  let q := (endsAt u K c i (x 0)).2
  let n : Z := fun j => ⌊rawPoint u K c i x j⌋
  have t := shiftOuter hp hk.2.1 o (-n)
  have w : strip u K c i x ∈ segment ℝ (p+shift (-n)) (q+shift (-n)) := by
    change rawPoint u K c i x - shift n ∈ _
    rw [show shift (-n) = -shift n by ext j;simp [shift],sub_eq_add_neg,
      add_comm (rawPoint _ _ _ _ _),add_comm p,add_comm q]
    exact (mem_segment_translate _ _).mpr (openSegment_subset_segment _ _ _ s)
  have d := dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp w)
  have aux {P Q : Plane} (r : outerPair u K c P Q)
      (l : dist P (strip u K c i x) + dist (strip u K c i x) Q = dist P Q) : False := by
    have e : c*dist P Q = dist (v P) (v Q) := by
      rw [eq r.1,eq r.2.1];exact sub_eq_zero.mp r.2.2.2.1
    have f := b P
    rw [dist_comm _ P,dist_comm _ (v P)] at f
    linarith [b Q,dist_triangle (v P) (v (strip u K c i x)) (v Q),
      mul_lt_mul_of_pos_right ac (dist_pos.mpr r.2.2.1),congrArg (fun y => a*y) l]
  exact aux t d

theorem fullMeas (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (i : ℕ) :
    MeasurableSet (fullStrip u K c i) := by
  have a := (chartOnce hu hk hp).1 i
  have m := (hitMeas (rawClosed hu hk.1 c (codeAt i))).snd
  have f := (lineProps (codeAt i)).1
  have j : Measurable (fun x : Plane => x 0) := (show Continuous (fun x : Plane => x 0) by fun_prop).measurable
  have l : Measurable (fun x : Plane => x 1) := (show Continuous (fun x : Plane => x 1) by fun_prop).measurable
  have mb : MeasurableSet (stripBase u K c i) :=
    (a.preimage j).inter ((measurableSet_lt ((f.measurable.dist m.fst).neg.comp j) l).inter
      (measurableSet_lt l ((f.measurable.dist m.snd).comp j)))

  exact mb.inter (measurableSet_of_differentiableAt ℝ _)

theorem fullArea (hu : LipschitzWith k u) (hp : AffPer A u) (ha : X A ≤ 1)
    (hk : allowed u c K) (hc : 1 < c) (hv : LipschitzWith c.toNNReal v)
    (per : AffPer A v) (eq : EqOn v u K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    (levelNull : volume {p : Plane | X (jacobian u p) = c} = 0) :
    (∑' i, ∫ x in fullStrip u K c i, |(fderiv ℝ (extStrip u K c i) x).det| *
      (c + (jacobian v (extStrip u K c i x)).det/c)) ≤ outsideGain v c K := by
  have cp : 0 < c := by linarith
  refine le_trans (le_of_eq ?_) (regularArea hu.continuous hp hk hv cp eq)
  apply tsum_congr
  intro i
  let f := extStrip u K c i
  let g := fun x => c + (jacobian v x).det/c
  have changeVar (S : Set Plane) (m : MeasurableSet S) (s : S ⊆ fullStrip u K c i) :
      (∫ x in S, |(fderiv ℝ f x).det| * g (f x)) = ∫ y in f '' S, g y := by
    have d : ∀ x ∈ S, HasFDerivWithinAt f (fderiv ℝ f x) S x :=
      fun x h => (s h).2.hasFDerivAt.hasFDerivWithinAt
    have j : InjOn f S := by
      intro x a y b e
      unfold f at e
      rw [(axisExtend hu.continuous hp hk hv cp eq i).2 (s a).1,
          (axisExtend hu.continuous hp hk hv cp eq i).2 (s b).1] at e
      exact (stripUnique hu.continuous hp hk hv cp eq (s a).1 (s b).1 e).2
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume m d j]
    simp only [smul_eq_mul]
  refine (changeVar _ (fullMeas hu.continuous hp hk i) Subset.rfl).trans
    (Eq.trans ?_ (changeVar _ (regularMeas hu.continuous hp hk hv cp eq i)
      (fun _ h => ⟨h.1.1,h.2⟩)).symm)
  apply setIntegral_congr_set
  filter_upwards [stripAvoid hu hp ha hk hc hv per eq reg levelNull] with z h

  constructor
  · rintro ⟨x,a,rfl⟩
    exact ⟨x,⟨⟨a.1,h i ⟨x,a,rfl⟩⟩,a.2⟩,rfl⟩
  · rintro ⟨x,a,rfl⟩
    exact ⟨x,⟨a.1.1,a.2⟩,rfl⟩
#print axioms stripAvoid
#print axioms fullMeas
#print axioms fullArea

