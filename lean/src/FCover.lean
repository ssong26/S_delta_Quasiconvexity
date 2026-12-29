import FCross
open Set MeasureTheory Metric
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {p q : Plane}

def longCoordB (a : CrossCode) (x : Plane) := if a.1 = 0 then x 1 else x 0
theorem rationalHitBasic (mp : p ∈ K) (mq : q ∈ K) (sq : slack u c p q = 0) (h : positiveDir (p-q)) :
    ∃ i w, (w,p,q) ∈ rawHit u K c (codeAt i) ∧ (∀ j, ⌊p j⌋ = (codeAt i).2.2.2 j) := by
  obtain ⟨j,d⟩ : ∃ j, q j < p j := by
    rcases h with b|b
    · exact ⟨0,sub_pos.mp b⟩
    exact ⟨1,sub_pos.mp b.2⟩
  obtain ⟨t,l,r⟩ := exists_rat_btwn d
  obtain ⟨n,g⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr r) (sub_pos.mpr l))
  rw [one_div] at g
  let b : CrossCode := (j,t,n,fun k => ⌊p k⌋)
  obtain ⟨i,e⟩ := (show Function.Surjective codeAt from Classical.choose_spec (exists_surjective_nat CrossCode)) b
  let s := (p j-(t:ℝ))/(p j-q j)
  let x := (1-s) • p + s • q
  have k := sub_pos.mpr d
  have w : x j = t := by
    change (1-s)*p j + s*q j = (t:ℝ)
    unfold s
    field_simp
    ring
  have m : x ∈ segment ℝ p q :=
    ⟨1-s,s,sub_nonneg.mpr ((div_le_iff₀ k).mpr (by linarith)),div_nonneg (by linarith) k.le,by ring,rfl⟩
  have f : lineAt b (longCoordB b x) = x := by
    unfold b
    fin_cases j <;> ext j <;> fin_cases j <;> simp [lineAt,longCoordB,pair] at w ⊢ <;> grind
  refine ⟨i,longCoordB b x,?_⟩
  rw [e]
  refine ⟨⟨mp,mq,sq,?_,?_,?_⟩,fun _ => rfl⟩
  · change (t:ℝ) + ((n:ℝ)+1)⁻¹ ≤ p j
    linarith [(lt_min_iff.mp g).1]
  · change q j ≤ (t:ℝ) - ((n:ℝ)+1)⁻¹
    linarith [(lt_min_iff.mp g).2]
  · change dist p (lineAt b (longCoordB b x)) + dist (lineAt b (longCoordB b x)) q = _
    rw [f]
    exact dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp m)

set_option maxHeartbeats 600000 in
theorem cleanCover (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K)
    (a : outerPair u K c p q) (b : outerPair u K c q p)
    (clean : ∀ r ∈ K, slack u c p r = 0 → slack u c q r = 0 → areaSign p q r = 0)
    (h : positiveDir (p-q)) :
    mark p q ∈ ⋃ i, lineMark u K c i '' lineS u K c i := by
  obtain ⟨i,w,m,k⟩ := rationalHitBasic a.1 a.2.1 a.2.2.2.1 h
  have pos : 0 < margin (codeAt i) := by unfold margin;positivity
  have r : (codeAt i).2.1 + margin (codeAt i) ≤ p (codeAt i).1 := m.2.2.2.1
  have l : q (codeAt i).1 ≤ (codeAt i).2.1 - margin (codeAt i) := m.2.2.2.2.1
  have f := (lineProps (codeAt i)).2.2 w
  change lineAt (codeAt i) w (codeAt i).1 = _ at f
  have o : lineAt (codeAt i) w ∈ openSegment ℝ p q := by
    apply mem_openSegment_of_ne_left_right _ _
      (mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp m.2.2.2.2.2))
    · intro d;rw [← d] at f;linarith
    · intro d;rw [← d] at f;linarith
  have hit : (w,p,q) ∈ cleanHits u K c (codeAt i) := by
    refine ⟨⟨m,?_⟩,?_⟩
    · intro t
      obtain ⟨n,⟨z,⟨w',s,t⟩⟩,⟨⟨⟨⟨_,y⟩,d⟩,len⟩,dl⟩,g⟩ := mem_iUnion.mp t
      change z = (w,p,q) at g
      subst z
      change w = w' at d
      subst w'
      change ((n:ℝ)+1)⁻¹ ≤ dist (w,p,q) (w,s,t) at dl
      rcases fullChord hv hc.le eq a b clean y.1 y.2.1 y.2.2.1 o
        (mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp y.2.2.2.2.2)) len with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp only [dist_self] at dl
        exact (not_lt_of_ge dl) (by positivity)
      · have u₀ : (codeAt i).2.1 + margin (codeAt i) ≤ q (codeAt i).1 := y.2.2.2.1
        linarith
    · intro t
      obtain ⟨n,⟨z,r⟩,d,g⟩ := mem_iUnion.mp t
      change z = (w,p,q) at g
      subst z
      have v₀ : ((n:ℝ)+1)⁻¹ ≤ |areaSign p q r| := d.2.2.2
      rw [clean r d.1 d.2.1 d.2.2.1,abs_zero] at v₀
      exact (not_lt_of_ge v₀) (by positivity)
  have t : w ∈ Prod.fst '' cleanHits u K c (codeAt i) := ⟨(w,p,q),hit,rfl⟩
  have y : endsAt u K c i w = (p,q) :=
    congrArg Prod.snd (winnerInj _ (endsClean t).1 hit.1 rfl)
  unfold lineS
  rw [firstCovers]
  apply mem_iUnion.mpr
  refine ⟨i,w,⟨⟨t,?_⟩,?_⟩,?_⟩
  · simpa only [mem_ofPred_eq,y] using h
  · intro j
    change ⌊(endsAt u K c i w).1 j⌋ = _
    rw [y]
    exact k j
  · rw [lineMark,y]

#print axioms rationalHitBasic
#print axioms cleanCover




