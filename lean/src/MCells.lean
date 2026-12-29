import MFold
import MCharge
open Set MeasureTheory Metric Filter Topology
open scoped ENNReal
noncomputable section
namespace Morrey

theorem tileFinite {P : Set Plane} (k : IsCompact P) : ∃ T : Finset Z, ∀ x ∈ P, ∃ n ∈ T, x-shift n ∈ unitTile := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp k.isBounded
  let m : ℤ := ⌈|R|⌉+1
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-m) m,fun x h => ⟨fun i => ⌊x i⌋,?_,(tileUnique x).1⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  have a : |x i| ≤ |R| := by
    have := mem_closedBall_zero_iff.mp (hR h)
    have := (PiLp.norm_apply_le x i)
    rw [Real.norm_eq_abs] at this
    exact (this.trans ‹_›).trans (le_abs_self R)
  have b := Int.le_ceil |R|
  have b1 := Int.floor_le (x i)
  have b2 := Int.lt_floor_add_one (x i)
  have ab := abs_le.mp a
  rw [Finset.mem_Icc]
  constructor
  · have : ((-m : ℤ):ℝ) < ((⌊x i⌋+1 : ℤ):ℝ) := by unfold m;push_cast;linarith
    have := Int.cast_lt.mp this
    omega
  · have : ((⌊x i⌋ : ℤ):ℝ) < ((m : ℤ):ℝ) := by unfold m;push_cast;linarith
    exact (Int.cast_lt.mp this).le

theorem cells {P : Set Plane} (k : IsCompact P) (fin : μH[1] P ≠ ∞) (R : Plane → ℝ) (hR : ∀ s ∈ P, 0 < R s)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (M : ℕ) (s : Fin M → Plane) (n : Fin M → Z) (E : Fin M → Set Plane),
      (∀ i, s i ∈ P ∧ IsCompact (E i) ∧ E i ⊆ P ∧ (∀ x ∈ E i, dist x (s i) < R (s i)) ∧
        ∀ x ∈ E i, x-shift (n i) ∈ unitTile) ∧
      (Pairwise fun i j => Disjoint ((fun x => x+shift (n i)) ⁻¹' E i) ((fun x => x+shift (n j)) ⁻¹' E j)) ∧
      ∃ N : Finset Z, μH[1] (P \ ⋃ i, ⋃ m ∈ N, (fun x => x-shift m) ⁻¹' E i) ≤ ε := by
  classical
  obtain ⟨C,sC,cov⟩ := k.elim_nhds_subcover (fun s => ball s (R s)) (fun s m => ball_mem_nhds s (hR s m))
  obtain ⟨T,hT⟩ := tileFinite k
  let I := C ×ˢ T
  let e := I.equivFin
  let s := fun i : Fin I.card => (e.symm i).1.1
  let n := fun i : Fin I.card => (e.symm i).1.2
  have hs (i) : s i ∈ P := sC _ (Finset.mem_product.mp (e.symm i).2).1
  have hn (i) : n i ∈ T := (Finset.mem_product.mp (e.symm i).2).2
  let G := fun i => {x : Plane | x ∈ unitTile ∧ x+shift (n i) ∈ P ∩ ball (s i) (R (s i))}
  have mG (i) : MeasurableSet (G i) := by
    have : Measurable (fun x : Plane => x+shift (n i)) := by fun_prop
    exact unitTileMeas.inter (this (k.measurableSet.inter measurableSet_ball))
  let G' := fun i => G i \ ⋃ j, ⋃ _ : j < i, G j
  have mG' (i) : MeasurableSet (G' i) := (mG i).diff (.iUnion fun j => .iUnion fun _ => mG j)
  let Q := fun i => (fun x : Plane => x-shift (n i)) ⁻¹' G' i
  have mQ (i) : MeasurableSet (Q i) := by
    have : Measurable (fun x : Plane => x-shift (n i)) := by fun_prop
    exact this (mG' i)
  have QG {i x} (m : x ∈ Q i) : x-shift (n i) ∈ unitTile ∧ x ∈ P ∧ dist x (s i) < R (s i) := by
    have := m.1.2
    rw [sub_add_cancel] at this
    exact ⟨m.1.1,this.1,this.2⟩
  let N := Finset.image₂ (fun a b => a-b) T T
  let r : ℝ≥0∞ := ε/((I.card+1:ℕ)*(N.card+1:ℕ))
  have hr : r ≠ 0 := (ENNReal.div_pos he.ne' (by finiteness)).ne'
  have pick (i) : ∃ E ⊆ Q i, IsCompact E ∧ μH[1] (Q i \ E) < r := by
    have f : μH[1] (Q i) ≠ ∞ := measure_ne_top_of_subset (show Q i ⊆ P from fun x m => (QG m).2.1) fin
    have : IsFiniteMeasure ((μH[1] : Measure Plane).restrict P) := ⟨by rw [Measure.restrict_apply_univ];exact fin.lt_top⟩
    obtain ⟨E,a,b,d⟩ := (mQ i).exists_isCompact_diff_lt (μ := (μH[1] : Measure Plane).restrict P)
      (measure_ne_top _ _) hr
    refine ⟨E,a,b,?_⟩
    rwa [Measure.restrict_apply ((mQ i).diff b.measurableSet),inter_eq_left.mpr
      (show Q i \ E ⊆ P from fun x m => (QG m.1).2.1)] at d
  choose E EQ kE lE using pick
  refine ⟨I.card,s,n,E,fun i => ⟨hs i,kE i,fun x m => (QG (EQ i m)).2.1,fun x m => (QG (EQ i m)).2.2,
    fun x m => (QG (EQ i m)).1⟩,?_,N,?_⟩
  · have key (i j) (l : j < i) (x : Plane) (a : x+shift (n i) ∈ E i) (b : x+shift (n j) ∈ E j) : False := by
      have a' := EQ i a
      have b' := EQ j b
      change x+shift (n i)-shift (n i) ∈ G' i at a'
      change x+shift (n j)-shift (n j) ∈ G' j at b'
      rw [add_sub_cancel_right] at a' b'
      exact a'.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨l,b'.1⟩⟩)
    intro i j ne
    refine disjoint_left.mpr fun x a b => ?_
    rcases lt_or_gt_of_ne ne with l|l
    · exact key j i l x b a
    · exact key i j l x a b
  · have sub : P \ (⋃ i, ⋃ m ∈ N, (fun x => x-shift m) ⁻¹' E i) ⊆
        ⋃ i : Fin I.card, ⋃ m ∈ N, (fun x => x-shift m) ⁻¹' (Q i \ E i) := by
      rintro x ⟨xP,nx⟩
      obtain ⟨z,zC,xz⟩ := mem_iUnion₂.mp (cov xP)
      obtain ⟨a,aT,xa⟩ := hT x xP
      let j := e ⟨(z,a),Finset.mem_product.mpr ⟨zC,aT⟩⟩
      have ej : e.symm j = ⟨(z,a),Finset.mem_product.mpr ⟨zC,aT⟩⟩ := e.symm_apply_apply _
      have hj : x-shift a ∈ G j := by
        refine ⟨xa,?_⟩
        change x-shift a+shift (e.symm j).1.2 ∈ P ∩ ball (e.symm j).1.1 (R (e.symm j).1.1)
        rw [ej];simp only [sub_add_cancel];exact ⟨xP,xz⟩
      have ex : ∃ i, x-shift a ∈ G i := ⟨j,hj⟩
      obtain ⟨i,hi,mi⟩ : ∃ i, x-shift a ∈ G i ∧ ∀ j < i, x-shift a ∉ G j := by
        obtain ⟨i,a,b⟩ := (WellFounded.has_min (wellFounded_lt (α := Fin I.card)) {i | x-shift a ∈ G i} ex)
        exact ⟨i,a,fun j l m => b j m l⟩
      have q : x-shift (a-n i) ∈ Q i := by
        have w : shift (a-n i) = shift a-shift (n i) := by ext l;simp [shift]
        change x-shift (a-n i)-shift (n i) ∈ G' i
        rw [w,show x-(shift a-shift (n i))-shift (n i) = x-shift a by abel]
        refine ⟨hi,fun m => ?_⟩
        obtain ⟨j,m⟩ := mem_iUnion.mp m
        obtain ⟨l,m⟩ := mem_iUnion.mp m
        exact mi j l m
      have mN : a-n i ∈ N := Finset.mem_image₂_of_mem aT (hn i)
      refine mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨a-n i,mN,q,fun m => nx ?_⟩⟩
      exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨a-n i,mN,m⟩⟩
    have one (i m) : μH[1] ((fun x : Plane => x-shift m) ⁻¹' (Q i \ E i)) ≤ r := by
      have := (IsometryEquiv.subRight (shift m)).hausdorffMeasure_preimage 1 (Q i \ E i)
      exact (this.trans_lt (lE i)).le
    refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (N.card:ℝ≥0∞)*r) fun i _ => ?_).trans ?_
    · refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun m _ => one i m).trans ?_)
      rw [Finset.sum_const,nsmul_eq_mul]
    · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,← mul_assoc]
      calc (I.card:ℝ≥0∞)*N.card*r ≤ ((I.card+1:ℕ)*(N.card+1:ℕ))*r := by
            gcongr <;> simp
        _ = ε := ENNReal.mul_div_cancel (by positivity) (by finiteness)
#print axioms cells
