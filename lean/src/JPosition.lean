import IFar
import FPartition
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey

theorem finitePatches {c β δ : ℝ} (hc : 0 < c) (hb : 0 < β) (hd : 0 < δ) :
    ∃ (n : ℕ) (J : Fin n → Patch),
      (∀ i, ∀ x ∈ ((J i).2 : Set Plane), ∀ y ∈ ((J i).2 : Set Plane), dist x y ≤ δ) ∧
      (∀ x ∈ cell, ∀ d : Plane, ‖d‖ = 1 → ∃ i, x ∈ ((J i).2 : Set Plane) ∧
        d ∈ closedBall ((J i).1.1 : Plane) (min (J i).1.2 (β/(4*c)))) := by
  classical
  let r := β/(4*c)
  obtain ⟨T,sub,fin,cov⟩ := (isCompact_sphere (0 : Plane) 1).finite_cover_balls
    (show 0 < r by unfold r;positivity)
  obtain ⟨U,_,uf,uc⟩ := compactCell.finite_cover_balls (half_pos hd)
  letI := fin.fintype
  letI := uf.fintype
  let f := (Fintype.equivFin (T × U)).symm
  let J : Fin (Fintype.card (T × U)) → Patch := fun i => ((⟨(f i).1.val,sub (f i).1.property⟩,r),
    ⟨closedBall (f i).2.val (δ/2),isCompact_closedBall _ _⟩)
  refine ⟨_,J,?_,?_⟩
  · intro i x a y b
    have l := mem_closedBall.mp (show x ∈ closedBall (f i).2.val (δ/2) from a)
    have k := mem_closedBall.mp (show y ∈ closedBall (f i).2.val (δ/2) from b)
    linarith [dist_triangle x (f i).2.val y,dist_comm y (f i).2.val]
  intro x a d b
  obtain ⟨q,m,k⟩ := mem_iUnion₂.mp (cov (mem_sphere_zero_iff_norm.mpr b))
  obtain ⟨y,l,h⟩ := mem_iUnion₂.mp (uc a)
  obtain ⟨i,j⟩ := f.surjective (⟨q,m⟩,⟨y,l⟩)
  refine ⟨i,?_⟩
  change x ∈ closedBall (f i).2.val (δ/2) ∧ d ∈ closedBall (f i).1.val (min r r)
  rw [j,min_self]
  exact ⟨ball_subset_closedBall h,ball_subset_closedBall k⟩

def rotatedRay (d : Plane) (θ : ℝ) :=
  pair (Real.cos θ*d 0 - Real.sin θ*d 1) (Real.sin θ*d 0 + Real.cos θ*d 1)

theorem rayRotationInj {d : Plane} (hd : ‖d‖ = 1) :
    InjOn (rotatedRay d) (Ioo 0 Real.pi) := by
  have l (θ : ℝ) : d 0 * rotatedRay d θ 0 + d 1 * rotatedRay d θ 1 = Real.cos θ := by
    have a := nsq d
    rw [hd,one_pow] at a
    simp [rotatedRay,pair]
    linarith [congrArg (fun t => t * Real.cos θ) a]
  intro x hx y hy e
  apply Real.strictAntiOn_cos.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
  rw [← l x,← l y,e]

theorem movingNull {ι E : Type} [Countable ι] [MeasurableSpace E] [MeasurableSingletonClass E]
    {ν : Measure EndIndex} [SFinite ν] {f : EndIndex → E} (mf : Measurable f)
    (a : ι → ℝ → E) (inj : ∀ i, InjOn (a i) (Ioo 0 Real.pi)) :
    ∀ᵐ θ : ℝ ∂volume, θ ∈ Ioo 0 Real.pi → ∀ i, ν {z | f z = a i θ} = 0 := by
  let B := {v : E | 0 < ν {z | f z = v}}
  have cb : B.Countable := Measure.countable_meas_level_set_pos mf
  have g (i) : ∀ᵐ θ : ℝ ∂volume, θ ∈ Ioo 0 Real.pi → ν {z | f z = a i θ} = 0 := by
    let S := Ioo 0 Real.pi ∩ (a i) ⁻¹' B
    have h : S.Countable := (show MapsTo (a i) S B from fun _ m => m.2).countable_of_injOn
      ((inj i).mono inter_subset_left) cb
    apply ae_iff.mpr
    exact measure_mono_null (fun θ m => by
      change ¬(_ → _) at m
      obtain ⟨p,q⟩ := not_imp.mp m
      exact ⟨p,pos_iff_ne_zero.mpr q⟩) (h.measure_zero volume)
  exact (ae_all_iff.mpr g).mono fun θ h m i => h i m

theorem generalPosition {u : Plane → Plane} {K : Set Plane} {c : ℝ}
    (hu : Continuous u) (hk : IsClosed K) {n m : ℕ}
    (directions : Fin n → Plane) (hd : ∀ i, ‖directions i‖ = 1)
    (edges : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Ioo (0:ℝ) δ,
      (∀ i, lineBase u K c {z | rayDir (tilePair u K c z).1 (tilePair u K c z).2 =
        rotatedRay (directions i) θ} = 0) ∧
      (∀ j : Fin 2, ∀ i, lineBase u K c {z | (tilePair u K c z).1 j = edges i + θ} = 0) := by
  let ν := lineBase u K c
  haveI : SFinite ν := by unfold ν lineBase chartBase;infer_instance
  have h := tileMeas hu hk c
  have d : Measurable (fun z => rayDir (tilePair u K c z).1 (tilePair u K c z).2) :=
    (h.fst.dist h.snd).inv.smul (h.fst.sub h.snd)
  have f := movingNull (ν := ν) d (fun i => rotatedRay (directions i)) (fun i => rayRotationInj (hd i))
  have e (j : Fin 2) := movingNull (ν := ν)
    (show Measurable (fun z => (tilePair u K c z).1 j) from
      (show Continuous (fun p : Plane => p j) by fun_prop).measurable.comp h.fst)
    (fun i t => edges i+t) (fun _ _ _ _ _ l => add_left_cancel l)
  have pos := (Measure.measure_Ioo_pos (volume : Measure ℝ)).mpr (lt_min hδ Real.pi_pos)
  by_contra bad
  apply pos.ne'
  apply measure_mono_null _ (ae_iff.mp (f.and (ae_all_iff.mpr e)))
  rintro θ ⟨a,b⟩ h
  have w : θ ∈ Ioo 0 Real.pi := ⟨a,(lt_min_iff.mp b).2⟩
  exact bad ⟨θ,⟨a,(lt_min_iff.mp b).1⟩,h.1 w,fun j => h.2 j w⟩
#print axioms finitePatches
#print axioms rayRotationInj
#print axioms movingNull
#print axioms generalPosition


theorem chargeAE {u : Plane → Plane} {K : Set Plane} {c β : ℝ}
    {n m k : ℕ} (J : Fin n → Patch) (V : Fin m → Plane) (E : Fin k → ℝ)
    (seams : ∀ i l, i ≠ l → ∀ p τ : Plane, ‖τ‖ = 1 →
      p ∈ ((J i).2 : Set Plane) → p ∈ ((J l).2 : Set Plane) →
      τ ∈ closedBall ((J i).1.1 : Plane) (min (J i).1.2 (β/(4*c))) →
      τ ∈ closedBall ((J l).1.1 : Plane) (min (J l).1.2 (β/(4*c))) →
      (∃ a, τ = V a) ∨ (∃ j : Fin 2, ∃ a, p j = E a))
    (nv : ∀ i, lineBase u K c {z | rayDir (tilePair u K c z).1 (tilePair u K c z).2 = V i} = 0)
    (ne : ∀ j : Fin 2, ∀ i, lineBase u K c {z | (tilePair u K c z).1 j = E i} = 0) :
    ∀ᵐ z ∂lineBase u K c, ∀ i, z ∈ eligible u K c β (J i) → z ∈ charge u K c β J i := by
  have a : ∀ᵐ z ∂lineBase u K c, ∀ i, rayDir (tilePair u K c z).1 (tilePair u K c z).2 ≠ V i :=
    ae_all_iff.mpr fun i => by rw [ae_iff]; simpa using nv i
  have b : ∀ᵐ z ∂lineBase u K c, ∀ j : Fin 2, ∀ i, (tilePair u K c z).1 j ≠ E i :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => by rw [ae_iff]; simpa using ne j i
  filter_upwards [a,b] with z h g
  intro i hi
  refine ⟨hi,?_⟩
  intro m
  obtain ⟨l,lt,hl⟩ := mem_iUnion₂.mp m
  rcases seams i l (ne_of_gt lt) (tilePair u K c z).1 _
      (rayUnit hi.1.1.1.2.2.2.2.1) hi.2 hl.2 hi.1.1.2 hl.1.1.2 with ⟨s,t⟩|⟨j,s,t⟩
  · exact h s t
  · exact g j s t
#print axioms chargeAE

