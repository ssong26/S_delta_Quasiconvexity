import KOut
open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c : ℝ}

def outRadius (hs : ContDiff ℝ ∞ u) (hc : 0 < c) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c) (M m : ℝ) (hm : 0 < m) :=
  Classical.choose (nearC hs hc hk reg M hm)

def outwardRegion (hs : ContDiff ℝ ∞ u) (hc : 0 < c) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c) : Set Plane :=
  ⋃ M : ℝ, ⋃ m : ℝ, ⋃ hm : 0 < m, outwardCone u K c M m (outRadius hs hc hk reg M m hm)

theorem outRegionCone (hs : ContDiff ℝ ∞ u) (hc : 0 < c) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c) (M : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ r > (0:ℝ), outwardCone u K c M m r ⊆ outwardRegion hs hc hk reg := by
  refine ⟨_,(Classical.choose_spec (nearC hs hc hk reg M hm)).1,?_⟩
  intro x mx
  exact mem_iUnion.mpr ⟨M,mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,mx⟩⟩⟩
theorem outRegionDisjoint (hs : ContDiff ℝ ∞ u) (hc : 0 < c) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c) :
    Disjoint K (outwardRegion hs hc hk reg) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨M,a⟩ := mem_iUnion.mp h
  obtain ⟨m,b⟩ := mem_iUnion.mp a
  obtain ⟨hm,d⟩ := mem_iUnion.mp b
  exact disjoint_left.mp (Classical.choose_spec (nearC hs hc hk reg M hm)).2 hx d
#print axioms outRegionCone
#print axioms outRegionDisjoint

theorem angularError {x s t : Plane} {d r : ℝ} (ht : ‖t‖ = 1) (hd : 0 < d)
    (dr : d < r/2) (err : dist x (s+d • t) < min 1 (r/2)*d) :
    x ≠ s ∧ dist x s < r ∧ dist (rayDir x s) t < r := by
  have a := err.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le)
  have b := err.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le)
  have g : dist (s+d • t) s = d := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,ht,mul_one,Real.norm_eq_abs,abs_of_pos hd]
  have n : x ≠ s := by intro e;rw [e,dist_comm,g] at a;linarith
  refine ⟨n,by linarith [dist_triangle x (s+d • t) s],?_⟩
  have h : dist (d • rayDir x s) (x-s) = |d-dist x s| := by
    conv_lhs => rhs;rw [← rayScale x s]
    rw [dist_eq_norm,← sub_smul,norm_smul,rayUnit n,mul_one,Real.norm_eq_abs]
  have l : |d-dist x s| ≤ dist x (s+d • t) := by
    rw [abs_le]
    constructor <;> linarith [dist_triangle x (s+d • t) s,dist_triangle (s+d • t) x s,dist_comm x (s+d • t)]
  have e : dist (x-s) (d • t) = dist x (s+d • t) := by
    rw [dist_eq_norm,dist_eq_norm,sub_sub]
  have j := dist_triangle (d • rayDir x s) (x-s) (d • t)
  rw [h,e,dist_smul₀,Real.norm_eq_abs,abs_of_pos hd] at j
  exact lt_of_mul_lt_mul_left (by linarith : d*dist (rayDir x s) t < d*r) hd.le

theorem nearCDepth (hs : ContDiff ℝ ∞ u) (hc : 0 < c) (hk : allowed u c K)
    (reg : ∀ p ∈ K, X (jacobian u p) ≤ c) (M : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ η > (0:ℝ), ∀ s ∈ K, ∀ q ∈ K, ‖s‖ ≤ M → ‖q‖ ≤ M →
      m ≤ dist s q → slack u c s q = 0 →
      fderiv ℝ u s (rayDir s q) = c • rayDir (u s) (u q) →
      m ≤ inner ℝ (rayDir (u s) (u q)) (bend u s (rayDir s q)) →
      ∀ d ∈ Ioo (0:ℝ) η, ∀ t : Plane, t = rayDir s q ∨ t = -rayDir s q →
        ∀ x ∈ K, η*d ≤ dist x (s+d • t) := by
  obtain ⟨r,hr,sub⟩ := outRegionCone hs hc hk reg M hm
  refine ⟨min 1 (r/2),by positivity,?_⟩
  intro s ms q mq bs bq l k sat b d hd t et x mx
  by_contra! err
  have u1 := rayUnit (dist_pos.mp (hm.trans_le l))
  have ht : ‖t‖ = 1 := by rcases et with e|e <;> simp [e,u1]
  obtain ⟨n,a,y⟩ := angularError ht hd.1 (lt_min_iff.mp hd.2).2 err
  apply disjoint_left.mp (outRegionDisjoint hs hc hk reg) mx
  refine sub ⟨s,ms,q,mq,bs,bq,l,k,sat,b,n,a,?_⟩
  rcases et with rfl|rfl
  · exact Or.inl y
  · exact Or.inr y
#print axioms angularError
#print axioms nearCDepth
