import FRegular
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
def live (K : Set Plane) (e : Facing) :=
  {p : Plane | ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧ p+t • (e.1 : Plane) ∈ K}
theorem liveMeas {K : Set Plane} (h : IsClosed K) (e : Facing) : MeasurableSet (live K e) := by
  let S := fun (i j : ℕ) => {z : Plane × ℝ | ((j:ℝ)+1)⁻¹ ≤ z.2 ∧
    z.2 ≤ ((i:ℝ)+1)⁻¹ ∧ z.1 + z.2 • (e.1 : Plane) ∈ K}
  have m (i j : ℕ) : MeasurableSet (Prod.fst '' S i j) := by
    have k : IsClosed (S i j) := by
      simp only [S,ofPred_and]
      exact (isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_const).inter (h.preimage
          (show Continuous (fun z : Plane × ℝ => z.1 + z.2 • (e.1 : Plane)) by fun_prop)))
    obtain ⟨s,l,w⟩ := (isSigmaCompact_univ.of_isClosed_subset k (subset_univ _)).image continuous_fst
    rw [← w]
    exact MeasurableSet.iUnion fun n => (l n).measurableSet
  have a : live K e = ⋂ i, ⋃ j, Prod.fst '' S i j := by
    ext p
    simp only [mem_iInter,mem_iUnion]
    constructor
    · intro l i
      obtain ⟨t,b,d,g⟩ := l ((i:ℝ)+1)⁻¹ (by positivity)
      obtain ⟨j,w⟩ := exists_nat_one_div_lt b
      rw [one_div] at w
      exact ⟨j,(p,t),⟨w.le,d,g⟩,rfl⟩
    · intro l δ d
      obtain ⟨i,b⟩ := exists_nat_one_div_lt d
      rw [one_div] at b
      obtain ⟨j,⟨p,t⟩,⟨f,g,m⟩,rfl⟩ := l i
      exact ⟨t,lt_of_lt_of_le (by positivity : 0 < ((j:ℝ)+1)⁻¹) f,g.trans b.le,m⟩
  rw [a]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion (m i)

def liveMeasure (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (j : Patch) :=
  (projected u K c β j).restrict (live K j.1)
def liveCharge (u : Plane → Plane) (K : Set Plane) (c β : ℝ) {n : ℕ} (J : Fin n → Patch) (i : Fin n) :=
  charge u K c β J i ∩ (fun z => (tilePair u K c z).1) ⁻¹' live K (J i).1

variable {u : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}
theorem liveOuter (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (hb : 0 < β) {p q : Plane} {e : Facing} (m : (p,q) ∈ arcPairs u K c β e)
    (l : p ∈ live K e) : outerPair u K c q p := by
  obtain ⟨⟨a,b,d,x,n,s⟩,arc⟩ := m
  change slack u c p q = 0 at s
  have sym : slack u c q p = 0 := by simpa only [slack,dist_comm] using s
  refine ⟨d,b,n.symm,sym,?_⟩
  intro y my sy r
  by_contra! g
  have w := rayBeyond n.symm r g.le
  have ne : p ≠ y := by intro t;rw [t] at g;exact g.false
  have cp : 0 < c := by linarith
  have eq : p + dist y p • rayDir p q = y := by
    have f := rayScale q y
    have j : rayDir q p = -rayDir p q := by rw [rayDir,rayDir,dist_comm,← smul_neg,neg_sub]
    rw [r,j,w,add_smul,smul_neg,smul_neg,dist_comm q p,rayScale] at f
    rw [dist_comm y p]
    exact sub_left_inj.mp (show (p+dist p y • rayDir p q)-q = y-q by
      rw [← neg_sub q y,← f];abel)
  have tight : dist (u p) (u y) = c*dist y p := by
    have i := hk.2.2.dist_le_mul p b y my
    rw [Real.coe_toNNReal _ cp.le] at i
    unfold slack at sy sym
    rw [dist_comm y p]
    linarith [dist_triangle (u q) (u p) (u y),congrArg (fun z => c*z) w]
  obtain ⟨δ,hδ,k⟩ := uniformChord hs hb
  obtain ⟨t,ht,le,z⟩ := l (min δ (dist y p)) (lt_min hδ (dist_pos.mpr ne.symm))
  have j : dist (p+t • (e.1 : Plane)) p = t := by
    rw [dist_self_add_left,norm_smul,mem_sphere_zero_iff_norm.mp e.1.property,mul_one,
      Real.norm_eq_abs,abs_of_pos ht]
  have i := k p a c x _ (j.le.trans (le_min_iff.mp le).1)
  rw [j] at i
  have f := hk.2.2.dist_le_mul _ z _ my
  rw [Real.coe_toNNReal _ cp.le] at f
  have y₀ := f.trans (mul_le_mul_of_nonneg_left (toward (rayUnit n) eq ht.le (le_min_iff.mp le).2) cp.le)
  have b₀ : dist (rayDir p q) (e.1 : Plane) ≤ β/(4*c) :=
    (mem_closedBall.mp arc).trans (min_le_right _ _)
  have n₀ := (le_div_iff₀ (by linarith : 0 < 4*c)).mp b₀
  rw [dist_comm (u (p+_))] at i
  linarith [mul_le_mul_of_nonneg_left n₀ ht.le,mul_pos hb ht,
    dist_triangle (u p) (u (p+t • (e.1 : Plane))) (u y)]
#print axioms liveMeas
#print axioms liveOuter
