import FFoot
import FDebit
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey

def unitTile := {p : Plane | ∀ i, p i ∈ Ico (0:ℝ) 1}
def projected (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (j : Patch) :=
  (sliceMeasure u K c β j).restrict unitTile

def endPair (u : Plane → Plane) (K : Set Plane) (c : ℝ) (z : EndIndex) : Plane × Plane :=
  let d := endsAt u K c z.1 z.2.1
  if z.2.2 then d.swap else d

def inTile (p : Plane) := p - shift (fun i => ⌊p i⌋)
def tilePair (u : Plane → Plane) (K : Set Plane) (c : ℝ) (z : EndIndex) :=
  let a := endPair u K c z
  (inTile a.1,inTile a.1-(a.1-a.2))

def maxGraph (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (e : Facing) :=
  {z ∈ arcPairs u K c β e | sliceW u K c β e z.1 = dist z.1 z.2 / sliceD u c e z.1 z.2}

def eligible (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (j : Patch) :=
  tilePair u K c ⁻¹' (maxGraph u K c β j.1 ∩ Prod.fst ⁻¹' (j.2 : Set Plane))

def charge (u : Plane → Plane) (K : Set Plane) (c β : ℝ) {n : ℕ} (J : Fin n → Patch) (i : Fin n) :=
  eligible u K c β (J i) \ ⋃ l < i, eligible u K c β (J l)

variable {u : Plane → Plane} {K : Set Plane} {A : Mat} {c β : ℝ}
theorem tileUnique (x : Plane) : inTile x ∈ unitTile ∧ proj (inTile x) = proj x := by
  constructor
  · intro i
    change x i - (⌊x i⌋:ℝ) ∈ Ico (0:ℝ) 1
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (x i)]⟩
  · have h : inTile x + shift (fun i => ⌊x i⌋) = x := sub_add_cancel _ _
    exact (projShift _ _).symm.trans (congrArg proj h)

theorem tileMark (u : Plane → Plane) (K : Set Plane) (c : ℝ) (z : EndIndex) :
    bothEnds (lineMark u K c) z = mark (tilePair u K c z).1 (tilePair u K c z).2 := by
  have t : bothEnds (lineMark u K c) z = mark (endPair u K c z).1 (endPair u K c z).2 := by
    unfold bothEnds lineMark endPair
    split <;> simp [*,markReverse]
  rw [t]
  simp only [tilePair,mark,(tileUnique _).2,sub_sub_cancel]

theorem tileMeas (h : Continuous u) (k : IsClosed K) (c : ℝ) : Measurable (tilePair u K c) := by
  have m : Measurable (endPair u K c) := by
    apply measurable_from_prod_countable_right
    intro i
    apply measurable_from_prod_countable_left
    intro b
    have a := (hitMeas (rawClosed h k c (codeAt i))).snd
    cases b
    · exact a
    · exact a.snd.prodMk a.fst
  have d : Measurable (fun x : Plane => (fun i => ⌊x i⌋) : Plane → Z) := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_countable'
    intro n
    have h : Measurable (fun x : Plane => x i) := (show Continuous (fun x : Plane => x i) by fun_prop).measurable
    simpa only [preimage,mem_singleton_iff,Int.floor_eq_iff,mem_Ico] using
      (h (measurableSet_Ico (a := (n:ℝ)) (b := (n:ℝ)+1)))
  have b := m.fst.sub (((measurable_of_countable shift).comp d).comp m.fst)
  exact b.prodMk (b.sub (m.fst.sub m.snd))

theorem chargeMeas (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : IsClosed K) (hb : 0 < β) {n : ℕ} (J : Fin n → Patch) (i : Fin n) :
    MeasurableSet (charge u K c β J i) := by
  have el (j : Patch) : MeasurableSet (eligible u K c β j) := by
    have hu := hs.continuous
    have b := hs.continuous_fderiv one_ne_zero
    have g : Measurable (fun z : Plane × Plane => dist z.1 z.2 / sliceD u c j.1 z.1 z.2) := by
      unfold sliceD rayDir
      fun_prop
    have f : Measurable (fun z : Plane × Plane => sliceW u K c β j.1 z.1) := (sliceUSC hs ha hp hc hk hb j.1).measurable.comp measurable_fst
    exact (((arcCompact hs ha hp hc hk hb j.1).measurableSet.inter (measurableSet_eq_fun f g)).inter
      (j.2.isCompact.measurableSet.preimage measurable_fst)).preimage (tileMeas hu hk c)
  exact (el _).diff (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => el _)

theorem chargeDisjoint (u : Plane → Plane) (K : Set Plane) (c β : ℝ) {n : ℕ} (J : Fin n → Patch) :
    Pairwise (Function.onFun Disjoint (charge u K c β J)) := by
  intro i j h
  apply disjoint_left.mpr
  intro z a b
  rcases lt_or_gt_of_ne h with l|l
  · exact b.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨l,a.1⟩⟩)
  exact a.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨l,b.1⟩⟩)

theorem chargeSeparate (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (hb : 0 < β)
    (K : Set Plane) (c : ℝ) {n : ℕ} (J : Fin n → Patch) (i : Fin n) :
    Disjoint (charge u K c β J i)
      (nearOwner (direction ∘ bothEnds (lineMark u K c)) (endX u) c) := by
  apply disjoint_left.mpr
  intro z a b
  have l : X (jacobian u (tilePair u K c z).1) ≤ c-β := a.1.1.1.1.2.2.2.1
  change endX u (bothEnds (lineMark u K c) z).1 = c at b
  rw [tileMark,mark,endX_proj hs hp] at b
  linarith
#print axioms tileUnique
#print axioms tileMark
#print axioms tileMeas
#print axioms chargeMeas
#print axioms chargeDisjoint
#print axioms chargeSeparate


