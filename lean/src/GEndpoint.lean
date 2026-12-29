import GGraph
open Set MeasureTheory Metric
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β : ℝ}

theorem finiteFibers (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (hb : 0 < β) :
    ∃ N : ℕ, ∀ (e : Facing) (z : ℝ),
      let B := {p ∈ Prod.fst '' arcPairs u K c β e | crossCoord e p = z}
      B.Finite ∧ B.ncard ≤ N := by
  classical
  obtain ⟨r,hr,g⟩ := graphDistance hs hc hk hb
  obtain ⟨T,_,fin,cov⟩ := compactCell.finite_cover_balls (half_pos hr)
  refine ⟨T.ncard,?_⟩
  intro e z B
  have chooseCenter : ∀ p ∈ B, ∃ y ∈ T, dist p y < r/2 := by
    intro p h
    obtain ⟨⟨x,q⟩,a,rfl⟩ := h.1
    obtain ⟨y,m,h⟩ := mem_iUnion₂.mp (cov a.1.1)
    exact ⟨y,m,mem_ball.mp h⟩
  choose! f m l using chooseCenter
  have j : InjOn f B := by
    intro p a y b eq
    have h := l p a
    rw [eq] at h
    have d := g e p y a.1 b.1 (by linarith [l y b,dist_triangle p (f y) y,dist_comm y (f y)])
    rw [a.2,b.2,dist_self,mul_zero] at d
    exact dist_le_zero.mp d
  have sub : MapsTo f B T := fun p a => m p a
  exact ⟨fin.of_injOn sub j,ncard_le_ncard_of_injOn f sub j fin⟩

set_option maxHeartbeats 900000 in
theorem endpointLip (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (hb : 0 < β) :
    ∃ r > (0:ℝ), ∀ {S : Set ℝ} {p q l d : ℝ → Plane} {a : ℝ → ℝ} {M : ℝ}
      {L H : NNReal}, 0 ≤ M → LipschitzOnWith L l S → LipschitzOnWith H d S →
      (∀ x ∈ S, (p x,q x) ∈ farPairs u K c β ∧ d x = rayDir (p x) (q x) ∧
        p x = l x + a x • d x ∧ |a x| ≤ M) →
      (∀ x ∈ S, ∀ y ∈ S, dist (p x) (p y) ≤ r) →
      LipschitzOnWith (2/(β/(8*c)) * ((L:ℝ)+M*H)).toNNReal p S := by
  obtain ⟨r,hr,g⟩ := endpointTransverse hs hc hk hb
  refine ⟨r,hr,?_⟩
  intro S p q l d a M L H hM ll ld info diam
  have cp : 0 < c := by linarith
  have aux (x) (hx : x ∈ S) (y) (hy : y ∈ S) (order : a y ≤ a x) :
      dist (p x) (p y) ≤ 2/(β/(8*c)) * ((L:ℝ)+M*H) * dist x y := by
    obtain ⟨b,t,w,_⟩ := info x hx
    obtain ⟨k,_,v,m⟩ := info y hy
    have un : ‖d x‖ = 1 := t ▸ rayUnit b.2.2.2.2.1
    let e : Facing := (⟨d x,mem_sphere_zero_iff_norm.mpr un⟩,0)
    have i : (p x,q x) ∈ arcPairs u K c β e := by
      refine ⟨b,mem_closedBall.mpr ?_⟩
      change dist (rayDir (p x) (q x)) (d x) ≤ min 0 (β/(4*c))
      rw [t,dist_self];exact le_min le_rfl (by positivity)
    have f := g e _ _ i (p y) k.2.1 (diam x hx y hy) _ (sub_nonneg.mpr order)
    refine f.trans ?_
    rw [mul_assoc (2/(β/(8*c)))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : p x-p y-(a x-a y) • (e.1 : Plane) = l x-l y + a y • (d x-d y) := by
      change p x-p y-(a x-a y) • d x = _
      rw [w,v,sub_smul,smul_sub];abel
    rw [h,add_mul,mul_assoc M]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm]
    exact add_le_add (ll.dist_le_mul _ hx _ hy)
      (mul_le_mul m (ld.dist_le_mul _ hx _ hy) dist_nonneg hM)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases le_total (a y) (a x) with h|h
  · exact aux x hx y hy h
  rw [dist_comm,dist_comm x]
  exact aux y hy x hx h
#print axioms finiteFibers
#print axioms endpointLip

