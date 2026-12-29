import FCross
open Set MeasureTheory Metric
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}
def rawPoint (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (x : Plane) :=
  lineAt (codeAt i) (x 0) + x 1 • axis u K c i (x 0)
theorem rawInfo {i : ℕ} {x : Plane} (a : x ∈ stripBase u K c i) :
    let p := (endsAt u K c i (x 0)).1
    let q := (endsAt u K c i (x 0)).2
    outerPair u K c p q ∧ outerPair u K c q p ∧
      (∀ r ∈ K, slack u c p r = 0 → slack u c q r = 0 → areaSign p q r = 0) ∧
      rawPoint u K c i x ∈ openSegment ℝ p q := by
  have h := endsClean (show x 0 ∈ Prod.fst '' cleanHits u K c (codeAt i) from a.1.1.1.1)
  have o := hitOuter h.1
  refine ⟨o.1,o.2,?_,insideChord o.1.2.2.1 h.1.1.2.2.2.2.2 a.2.1 a.2.2⟩
  intro r m k l
  by_contra d
  obtain ⟨n,g⟩ := exists_nat_one_div_lt (abs_pos.mpr d)
  apply h.2
  rw [one_div] at g
  exact mem_iUnion.mpr ⟨n,((x 0,endsAt u K c i (x 0)),r),⟨m,k,l,g.le⟩,rfl⟩

set_option maxHeartbeats 800000 in
theorem shorterStrip (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K)
    {i j : ℕ} {x y : Plane} (a : x ∈ stripBase u K c i) (b : y ∈ stripBase u K c j)
    (e : strip u K c i x = strip u K c j y)
    (l : dist (endsAt u K c i (x 0)).1 (endsAt u K c i (x 0)).2 ≤
      dist (endsAt u K c j (y 0)).1 (endsAt u K c j (y 0)).2) :
    i = j ∧ x = y := by
  have r : proj (rawPoint u K c i x) = proj (rawPoint u K c j y) :=
    (tileUnique _).2.symm.trans ((congrArg proj e).trans (tileUnique _).2)
  obtain ⟨n,h⟩ := (show rawPoint u K c i x - rawPoint u K c j y ∈ range shift from
    QuotientAddGroup.eq_iff_sub_mem.mp r)
  have t : rawPoint u K c i x = rawPoint u K c j y + shift n := by rw [h];abel
  obtain ⟨o,g,f,m⟩ := rawInfo a
  obtain ⟨d,_,_,s⟩ := rawInfo b
  let p := (endsAt u K c j (y 0)).1
  let q := (endsAt u K c j (y 0)).2
  have k : rawPoint u K c i x ∈ segment ℝ (p+shift n) (q+shift n) := by
    rw [t,add_comm (rawPoint u K c j y),add_comm p,add_comm q]
    exact (mem_segment_translate _ _).mpr (openSegment_subset_segment _ _ _ s)
  have sh := shiftOuter hp hk.2.1 d n
  have ch := fullChord hv hc.le eq o g f sh.1 sh.2.1 sh.2.2.2.1 m k
    (by rw [dist_add_right];exact l)
  have uni := (chartOnce hu hk hp).2
  have w : (i,x 0,false) ∈ activeEnds (lineS u K c) := a.1
  have res : i = j ∧ x 0 = y 0 ∧ shift n = 0 := by
    rcases ch with ⟨a₁,a₂⟩|⟨a₁,a₂⟩
    · have e₀ : lineMark u K c i (x 0) = lineMark u K c j (y 0) :=
        (markSame _ _ _ _).mpr ⟨n,a₁,a₂⟩
      have z : (i,x 0,false) = (j,y 0,false) :=
        uni w (show (j,y 0,false) ∈ activeEnds (lineS u K c) from b.1) (congrArg direction e₀)
      obtain ⟨rfl,m₀,_⟩ := Prod.mk.inj z |>.imp_right Prod.mk.inj
      rw [m₀] at a₁
      exact ⟨rfl,m₀,by exact add_left_cancel (a₁.symm.trans (add_zero _).symm)⟩
    · have e₀ : lineMark u K c i (x 0) = opposite (lineMark u K c j (y 0)) := by
        unfold lineMark
        rw [markReverse]
        exact (markSame _ _ _ _).mpr ⟨n,a₁,a₂⟩
      have z : (i,x 0,false) = (j,y 0,true) :=
        uni w (show (j,y 0,true) ∈ activeEnds (lineS u K c) from b.1) (congrArg direction e₀)
      simp at z
  obtain ⟨rfl,m₀,v₀⟩ := res
  rw [v₀,add_zero] at t
  unfold rawPoint at t
  rw [← m₀] at t
  have k₀ : axis u K c i (x 0) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [axis,rayUnit g.2.2.1];norm_num)
  have m₁ := smul_left_injective ℝ k₀ (add_left_cancel t)
  exact ⟨rfl,by ext r;fin_cases r;exact m₀;exact m₁⟩

theorem stripUnique (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K)
    {i j : ℕ} {x y : Plane} (a : x ∈ stripBase u K c i) (b : y ∈ stripBase u K c j)
    (e : strip u K c i x = strip u K c j y) : i = j ∧ x = y := by
  rcases le_total (dist (endsAt u K c i (x 0)).1 (endsAt u K c i (x 0)).2)
    (dist (endsAt u K c j (y 0)).1 (endsAt u K c j (y 0)).2) with l|l
  · exact shorterStrip hu hp hk hv hc eq a b e l
  obtain ⟨h,g⟩ := shorterStrip hu hp hk hv hc eq b a e.symm l
  exact ⟨h.symm,g.symm⟩
#print axioms rawInfo
#print axioms shorterStrip
#print axioms stripUnique


