import FExtend
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
def areaSign (p q r : Plane) :=
  (q 0-p 0)*(r 1-p 1)-(q 1-p 1)*(r 0-p 0)
def thirdHit (u : Plane → Plane) (K : Set Plane) (c : ℝ) (n : ℕ) : Set (Hit × Plane) :=
  {z | z.2 ∈ K ∧ slack u c z.1.2.1 z.2 = 0 ∧ slack u c z.1.2.2 z.2 = 0 ∧
    ((n:ℝ)+1)⁻¹ ≤ |areaSign z.1.2.1 z.1.2.2 z.2|}
def cleanHits (u : Plane → Plane) (K : Set Plane) (c : ℝ) (a : CrossCode) :=
  winner (rawHit u K c a) \ ⋃ n, Prod.fst '' thirdHit u K c n
def endsAt (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (w : ℝ) :=
  (hitAt (rawHit u K c (codeAt i)) w).2
def lineDomain (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) :=
  (Prod.fst '' cleanHits u K c (codeAt i) ∩
    {w | positiveDir ((endsAt u K c i w).1-(endsAt u K c i w).2)}) ∩
    liftCell (fun w => (endsAt u K c i w).1) (codeAt i).2.2.2
def lineMark (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (w : ℝ) :=
  mark (endsAt u K c i w).1 (endsAt u K c i w).2
variable {u : Plane → Plane} {K : Set Plane} {c : ℝ}

theorem cleanMeas (hu : Continuous u) (hk : IsClosed K) (c : ℝ) (a : CrossCode) :
    MeasurableSet (Prod.fst '' cleanHits u K c a) := by
  apply MeasurableSet.image_of_measurable_injOn _ measurable_fst
    ((winnerInj (rawHit u K c a)).mono sdiff_subset)
  apply (winnerMeas (rawClosed hu hk c a)).diff
  apply MeasurableSet.iUnion
  intro n
  have d : IsClosed (thirdHit u K c n) := by
    simp only [thirdHit,ofPred_and]
    exact (hk.preimage continuous_snd).inter ((isClosed_eq (by unfold slack;fun_prop) continuous_const).inter
      ((isClosed_eq (by unfold slack;fun_prop) continuous_const).inter
        (isClosed_le continuous_const (by unfold areaSign;fun_prop))))
  obtain ⟨s,k,e⟩ := (isSigmaCompact_univ.of_isClosed_subset d (subset_univ _)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion (fun i => (k i).measurableSet)

theorem endsClean {i : ℕ} {w : ℝ} (h : w ∈ Prod.fst '' cleanHits u K c (codeAt i)) :
    (w,endsAt u K c i w) ∈ cleanHits u K c (codeAt i) := by
  obtain ⟨x,m,rfl⟩ := h
  have d := hitSpec (show x.1 ∈ Prod.fst '' winner (rawHit u K c (codeAt i)) from ⟨x,m.1,rfl⟩)
  unfold endsAt
  rw [winnerInj _ d.1 m.1 d.2]
  exact m

theorem lineInput (hu : Continuous u) (hk : IsClosed K) (c : ℝ) (i : ℕ) :
    MeasurableSet (lineDomain u K c i) ∧ Measurable (lineMark u K c i) ∧
    InjOn (lineMark u K c i) (lineDomain u K c i) ∧
    ∀ w ∈ lineDomain u K c i, positiveDir (lineMark u K c i w).2 := by
  have d := hitMeas (rawClosed hu hk c (codeAt i))
  have p := d.snd.fst
  have q := d.snd.snd
  refine ⟨((cleanMeas hu hk c _).inter (directionFilter (p.sub q))).inter (liftMeas p _),
    (projC.measurable.comp p).prodMk (p.sub q),?_,fun _ h => h.1.2⟩
  have l := liftUnique (p := fun w => (endsAt u K c i w).1)
    (q := fun w => (endsAt u K c i w).2) (S := Prod.fst '' cleanHits u K c (codeAt i))
    (n := (codeAt i).2.2.2) (lineAt (codeAt i)) (lineProps _).2.1.injOn
    (lineN (codeAt i)) (codeAt i).2.1 (fun _ m => hitLine (endsClean m).1.1)
  exact fun _ a _ b => l ⟨a.1.1,a.2⟩ ⟨b.1.1,b.2⟩

theorem lineOuter {i : ℕ} {w : ℝ} (h : w ∈ lineDomain u K c i) :
    ∃ p q, lineMark u K c i w = mark p q ∧ outerPair u K c p q ∧ outerPair u K c q p ∧
      ∀ r ∈ K, slack u c p r = 0 → slack u c q r = 0 → areaSign p q r = 0 := by
  have a := endsClean h.1.1
  have b := hitOuter a.1
  refine ⟨_,_,rfl,b.1,b.2,?_⟩
  intro r m k l
  by_contra d
  obtain ⟨n,g⟩ := exists_nat_one_div_lt (abs_pos.mpr d)
  apply a.2
  rw [one_div] at g
  exact mem_iUnion.mpr ⟨n,((w,endsAt u K c i w),r),⟨m,k,l,g.le⟩,rfl⟩
#print axioms cleanMeas
#print axioms endsClean
#print axioms lineInput
#print axioms lineOuter
