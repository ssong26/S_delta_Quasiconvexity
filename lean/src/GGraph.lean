import GGap
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β : ℝ}
theorem transverseBound {p y e : Plane} {s a : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (he : ‖e‖ = 1) (exc : p ≠ y → a ≤ dist e (rayDir p y)) :
    dist p y ≤ 2/a * ‖p-y-s • e‖ := by
  by_cases h : p = y
  · rw [h,dist_self];positivity
  have l := mul_le_mul_of_nonneg_left (exc h) (dist_nonneg (x := p) (y := y))
  rw [← Real.norm_of_nonneg (dist_nonneg (x := p) (y := y))] at l
  have w : dist p y * a ≤ dist (dist p y • e) (p-y) := by
    rw [← rayScale p y,dist_smul₀]
    simpa only [Real.norm_of_nonneg dist_nonneg] using l
  have k := dist_triangle (dist p y • e) (s • e) (p-y)
  rw [dist_eq_norm _ (s • e),← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs,dist_comm (s • e),
    dist_eq_norm (p-y)] at k
  have m := abs_norm_sub_norm_le (p-y) (s • e)
  rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg hs,← dist_eq_norm] at m
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith

theorem endpointTransverse (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (hb : 0 < β) :
    ∃ r > (0:ℝ), ∀ (e : Facing) (p q : Plane), (p,q) ∈ arcPairs u K c β e →
      ∀ y ∈ K, dist p y ≤ r → ∀ s : ℝ, 0 ≤ s →
        dist p y ≤ 2/(β/(8*c)) * ‖p-y-s • (e.1 : Plane)‖ := by
  obtain ⟨r,hr,g⟩ := arcCone hs hc hk hb
  refine ⟨r,hr,?_⟩
  intro e p q a y m d s h
  have cp : 0 < c := by linarith
  apply transverseBound (by positivity) h (mem_sphere_zero_iff_norm.mp e.1.property)
  intro n
  by_contra! j
  apply g e p q a _ (rayUnit n) j.le _ (dist_pos.mpr n) d
  rwa [rayScale,sub_sub_cancel]

theorem graphDistance (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (hb : 0 < β) :
    ∃ r > (0:ℝ), ∀ (e : Facing) (p y : Plane),
      p ∈ Prod.fst '' arcPairs u K c β e → y ∈ Prod.fst '' arcPairs u K c β e →
      dist p y ≤ r → dist p y ≤ 2/(β/(8*c)) * dist (crossCoord e p) (crossCoord e y) := by
  obtain ⟨r,hr,g⟩ := endpointTransverse hs hc hk hb
  refine ⟨r,hr,?_⟩
  have aux (e : Facing) (p y : Plane) (a : p ∈ Prod.fst '' arcPairs u K c β e)
      (b : y ∈ Prod.fst '' arcPairs u K c β e) (d : dist p y ≤ r)
      (h : 0 ≤ (e.1 : Plane) 0*(p 0-y 0)+(e.1 : Plane) 1*(p 1-y 1)) :
      dist p y ≤ 2/(β/(8*c)) * dist (crossCoord e p) (crossCoord e y) := by
    obtain ⟨⟨p,q⟩,a,rfl⟩ := a
    obtain ⟨⟨y,z⟩,b,rfl⟩ := b
    let v := (e.1 : Plane)
    let w := pair (-v 1) (v 0)
    have hw : ‖w‖ = 1 := by
      have j : ‖w‖ ^ 2 = 1 := by
        rw [nsq]
        simp [w,pair,v]
        linarith [coordUnit e]
      nlinarith [norm_nonneg w]
    have f : p-y-(v 0*(p 0-y 0)+v 1*(p 1-y 1)) • v =
        (crossCoord e p - crossCoord e y) • w := by
      ext i
      fin_cases i <;> simp [crossCoord,w,pair,v] <;>
        linarith [congrArg (fun t => t*(p 0-y 0)) (coordUnit e),
          congrArg (fun t => t*(p 1-y 1)) (coordUnit e)]
    refine (g e p q a y b.1.2.1 d _ h).trans_eq ?_
    change 2/(β/(8*c)) * ‖p-y-(v 0*(p 0-y 0)+v 1*(p 1-y 1)) • v‖ = _
    rw [f,norm_smul,hw,mul_one,Real.norm_eq_abs,Real.dist_eq]
  intro e p y a b d
  by_cases j : 0 ≤ (e.1 : Plane) 0*(p 0-y 0)+(e.1 : Plane) 1*(p 1-y 1)
  · exact aux e p y a b d j
  rw [dist_comm,dist_comm (crossCoord e p)]
  exact aux e y p b a (by rwa [dist_comm]) (by linarith)
#print axioms transverseBound
#print axioms endpointTransverse
#print axioms graphDistance

