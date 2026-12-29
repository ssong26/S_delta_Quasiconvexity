import FCover
import FSharp
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c β : ℝ} {p q r : Plane} {A : Mat}

theorem spanTriangle {S : Set Plane} (a : p ∈ S) (b : q ∈ S) (d : r ∈ S)
    (h : areaSign p q r ≠ 0) : affineSpan ℝ S = ⊤ := by
  let T := affineSpan ℝ S
  have m : p ∈ T := subset_affineSpan ℝ S a
  have n : q-p ∈ T.direction := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S b) m
  have l : r-p ∈ T.direction := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S d) m
  apply top_unique
  intro x _
  let t := areaSign p x r / areaSign p q r
  let s := areaSign p q x / areaSign p q r
  have eq : x = (t • (q-p)+s • (r-p)) +ᵥ p := by
    change x = (t • (q-p)+s • (r-p)) + p
    unfold t s

    ext i
    change x i = areaSign p x r / areaSign p q r * (q i-p i) + areaSign p q x / areaSign p q r * (r i-p i) + p i
    field_simp [h]
    fin_cases i <;> unfold areaSign <;> simp <;> ring
  rw [eq]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (T.direction.add_mem (T.direction.smul_mem t n) (T.direction.smul_mem s l)) m

theorem notTriangle (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K)
    (a : outerPair u K c p q) (mp : p ∈ cell) (x : X (jacobian u p) < c)
    (nb : p ∉ blockPoints u v c K) :
    ∀ r ∈ K, slack u c p r = 0 → slack u c q r = 0 → areaSign p q r = 0 := by
  intro r mr s l
  by_contra z
  have t {i j} (m : i ∈ K) (n : j ∈ K) (b : slack u c i j = 0) :
      deficit v c i j = 0 := by rw [deficit,eq m,eq n,← sub_eq_zero.mp b,mul_pow,sub_self]
  have g := t a.1 a.2.1 a.2.2.2.1
  have k := t a.1 mr s
  have f := t a.2.1 mr l
  have d : isTight v c {p,q,r} := by
    rintro i (rfl|rfl|rfl) j (rfl|rfl|rfl) <;>
      first | assumption | (rwa [deficitSym]) | simp [deficit]
  obtain ⟨S,sub,m⟩ := tightMax d
  have w := spanTriangle (sub (by simp : p ∈ ({p,q,r} : Set Plane)))
    (sub (by simp : q ∈ ({p,q,r} : Set Plane))) (sub (by simp : r ∈ ({p,q,r} : Set Plane))) z
  exact nb ⟨⟨mp,a.1⟩,x,S,⟨m,(tightConvex hv hc.le m).interior_nonempty_iff_affineSpan_eq_top.mpr w⟩,
    sub (by simp)⟩

theorem tileEq (a : p ∈ unitTile) (b : q ∈ unitTile) (e : proj p = proj q) : p = q := by
  obtain ⟨n,d⟩ := (show p-q ∈ range shift from QuotientAddGroup.eq_iff_sub_mem.mp e)
  have h : p = q+shift n := by rw [d];abel
  have z : n = 0 := by
    funext i
    have k : ⌊p i⌋ = 0 := Int.floor_eq_zero_iff.mpr (a i)
    have l : ⌊q i⌋ = 0 := Int.floor_eq_zero_iff.mpr (b i)
    rw [h] at k
    change ⌊q i+(n i:ℝ)⌋ = 0 at k
    change n i = 0
    simpa only [Int.floor_add_intCast,l,zero_add] using k
  rw [h,z,show shift 0 = 0 by ext i;simp [shift],add_zero]

theorem liveCover (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K)
    {j : Patch} (m : (p,q) ∈ arcPairs u K c β j.1) (l : p ∈ live K j.1)
    (tile : p ∈ unitTile) (box : p ∈ (j.2 : Set Plane)) (nb : p ∉ blockPoints u v c K) :
    ∃ z ∈ activeEnds (lineS u K c), z ∈ eligible u K c β j ∧ (tilePair u K c z).1 = p := by
  obtain ⟨_,r,h,a,b⟩ := sliceMax hs ha hp hc hk hb m
  have d := liveOuter hs hc hk hb h l
  have cp : 0 < c := by linarith
  have f := notTriangle hv cp eq a m.1.1 (lt_of_le_of_lt m.1.2.2.2.1 (by linarith)) nb
  have ex : ∃ z ∈ activeEnds (lineS u K c), bothEnds (lineMark u K c) z = mark p r := by
    rcases orientRay (sub_ne_zero.mpr a.2.2.1) with e|e
    · obtain ⟨i,w,k,t⟩ := mem_iUnion.mp (cleanCover hv cp eq a d f e)
      exact ⟨(i,w,false),k,t⟩
    · rw [neg_sub] at e
      have g : ∀ y ∈ K, slack u c r y = 0 → slack u c p y = 0 → areaSign r p y = 0 := by
        intro y my s t
        have i := f y my t s
        unfold areaSign at i ⊢
        linarith
      obtain ⟨i,w,k,t⟩ := mem_iUnion.mp (cleanCover hv cp eq d a g e)
      exact ⟨(i,w,true),k,(congrArg opposite t).trans (markReverse r p)⟩
  obtain ⟨z,t,y⟩ := ex
  rw [tileMark] at y
  have e : (tilePair u K c z).1 = p := tileEq (tileUnique _).1 tile (congrArg Prod.fst y)
  have j₀ : (tilePair u K c z).1-(tilePair u K c z).2 = p-r := congrArg Prod.snd y
  rw [e] at j₀
  have i : tilePair u K c z = (p,r) := Prod.ext e (sub_right_inj.mp j₀)
  refine ⟨z,t,?_,e⟩
  unfold eligible
  rw [mem_preimage,i]
  exact ⟨⟨h,b⟩,box⟩
#print axioms spanTriangle
#print axioms notTriangle
#print axioms tileEq
#print axioms liveCover

theorem tileIsMeas : MeasurableSet unitTile := by
  unfold unitTile
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (show Continuous (fun x : Plane => x i) by fun_prop).measurable

theorem projectedCover (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K) (j : Patch) :
    ∀ᵐ p ∂(liveMeasure u K c β j).restrict (blockPoints u v c K)ᶜ,
      ∃ z ∈ activeEnds (lineS u K c), z ∈ eligible u K c β j ∧ (tilePair u K c z).1 = p := by
  have k := footCompact hs ha hp hc hk.1 hb j
  have h : ∀ᵐ p ∂sliceMeasure u K c β j,
      p ∈ Prod.fst '' arcPairs u K c β j.1 ∩ (j.2 : Set Plane) := by
    have m := ((arcCompact hs ha hp hc hk.1 hb j.1).image continuous_fst).measurableSet.inter
      j.2.isCompact.measurableSet
    apply (ae_map_iff (footMeas k).aemeasurable m).mpr
    filter_upwards [ae_restrict_mem (k.image continuous_fst).measurableSet] with w hw
    exact ⟨(footOn k hw).1,(footOn k hw).2.1⟩
  have b : MeasurableSet (blockPoints u v c K) := (blockExceptional hs hv (by linarith) eq).measurableSet
  unfold liveMeasure projected
  rw [ae_restrict_iff' b.compl,ae_restrict_iff' (liveMeas hk.1 j.1),ae_restrict_iff' tileIsMeas]
  filter_upwards [h] with p m
  intro tile trace nb
  obtain ⟨⟨x,y⟩,a,rfl⟩ := m.1
  exact liveCover hs ha hp hc hk hb hv eq a trace tile m.2 nb

theorem uniqueCharge {n : ℕ} {J : Fin n → Patch} {i : Fin n} {z : EndIndex}
    (h : z ∈ eligible u K c β (J i)) : ∃! l, z ∈ charge u K c β J l := by
  classical
  let s := Finset.univ.filter fun l => z ∈ eligible u K c β (J l)
  have ne : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have a : z ∈ charge u K c β J (s.min' ne) := by
    refine ⟨(Finset.mem_filter.mp (s.min'_mem ne)).2,?_⟩
    intro m
    obtain ⟨l,k,d⟩ := mem_iUnion₂.mp m
    exact k.not_ge (s.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩))
  refine ⟨_,a,fun j m => ?_⟩
  by_contra d
  exact disjoint_left.mp (chargeDisjoint u K c β J d) m a
#print axioms tileIsMeas
#print axioms projectedCover
#print axioms uniqueCharge

