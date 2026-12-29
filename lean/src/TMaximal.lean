import TRayMax
open Set Metric
noncomputable section
namespace Morrey
theorem rayBeyond {p q y : Plane} (ne : p ≠ q) (e : rayDir p y = rayDir p q)
    (h : dist p q ≤ dist p y) : dist p y = dist p q + dist q y := by
  have a : q-y = (dist p y - dist p q) • rayDir p q := by
    rw [sub_smul,rayScale,← e,rayScale]
    abel
  have b : dist q y = dist p y - dist p q := by
    rw [dist_eq_norm,a,norm_smul,rayUnit ne,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),mul_one]
  linarith

set_option maxHeartbeats 800000 in
theorem maximalSegment {u : Plane → Plane} {A : Mat} {K : Set Plane} {p q : Plane} {c : ℝ}
    (hu : Continuous u) (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c)
    (hk : allowed u c K) (mp : p ∈ K) (mq : q ∈ K) (ne : p ≠ q) (sq : slack u c p q = 0) :
    ∃ x y, outerPair u K c x y ∧ outerPair u K c y x ∧
      dist x y = dist x p + dist p q + dist q y := by
  obtain ⟨D,hD,b⟩ := farMargin hu ha hp hc
  let B := closedBall p D ∩ K
  let S := B ×ˢ B ∩ {z : Plane × Plane | slack u c z.1 z.2 = 0} ∩
    {z | dist z.1 z.2 = dist z.1 p + dist p q + dist q z.2}
  have m {x y : Plane} (mx : x ∈ K) (my : y ∈ K) (s : slack u c x y = 0)
      (a : dist x y = dist x p + dist p q + dist q y) : (x,y) ∈ S := by
    have l : dist x y ≤ D := by
      by_contra! h
      unfold slack at s
      nlinarith [b x y h.le]
    refine ⟨⟨⟨⟨mem_closedBall.mpr ?_,mx⟩,⟨mem_closedBall.mpr ?_,my⟩⟩,s⟩,a⟩
    · linarith [dist_nonneg (x := p) (y := q),dist_nonneg (x := q) (y := y)]
    · rw [dist_comm y p]
      linarith [dist_triangle p q y,dist_nonneg (x := x) (y := p)]
  have k : IsCompact B := (isCompact_closedBall p D).inter_right hk.1
  have comp : IsCompact S := ((k.prod k).inter_right
    (isClosed_eq (by unfold slack;fun_prop) continuous_const)).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨⟨x,y⟩,⟨⟨⟨mx,my⟩,s⟩,a⟩,maxr⟩ := comp.exists_isMaxOn
    (show S.Nonempty from ⟨(p,q),m mp mq sq (by simp)⟩)
    (continuous_fst.dist continuous_snd).continuousOn
  change dist x y = dist x p + dist p q + dist q y at a
  change slack u c x y = 0 at s
  have n : x ≠ y := dist_pos.mp (by linarith [dist_pos.mpr ne,dist_nonneg (x := x) (y := p),dist_nonneg (x := q) (y := y)])
  refine ⟨x,y,⟨mx.2,my.2,n,s,?_⟩,⟨my.2,mx.2,n.symm,?_,?_⟩,a⟩
  · intro z mz sz e
    by_contra! h
    have l := rayBeyond n e h.le
    have t : dist x z = dist x p + dist p q + dist q z := by
      linarith [dist_triangle q y z,dist_triangle x p z,dist_triangle p q z]
    exact h.not_ge (maxr (a := (x,z)) (m mx.2 mz sz t))
  · simpa only [slack,dist_comm] using s
  · intro z mz sz e
    by_contra! h
    have l := rayBeyond n.symm e h.le
    rw [dist_comm y z,dist_comm y x] at l h
    rw [dist_comm x z] at l
    have t : dist z y = dist z p + dist p q + dist q y := by
      linarith [dist_triangle z x p,dist_triangle z p y,dist_triangle p q y]
    exact h.not_ge (maxr (a := (z,y)) (m mz my.2 (by simpa only [slack,dist_comm] using sz) t))
#print axioms rayBeyond
#print axioms maximalSegment



