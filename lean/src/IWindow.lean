import IGlobal
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}
def offset (L ε : ℝ) := pair (L*ε) (L*ε)
def arcRelease (u : Plane → Plane) (K : Set Plane) (c β ξ ε : ℝ) (e : Facing) :=
  {x ∈ K | X (jacobian u x) ≤ c-β ∧ ∃ y ∈ K, x ≠ y ∧
    rayDir x y ∈ closedBall (e.1 : Plane) (min e.2 (β/(4*c))) ∧
    slack u c x y < (1/2+ξ)*ε*dist x y}
def window (u : Plane → Plane) (K : Set Plane) (c β ξ L ε : ℝ) (j : Patch) :=
  arcRelease u K c β ξ ε j.1 ∩ (fun x => x + offset L ε) ⁻¹' (cell ∩ (j.2 : Set Plane))

theorem windowMeas (hs : ContDiff ℝ 1 u) (hk : IsClosed K)
    (c β ξ L ε : ℝ) (j : Patch) : MeasurableSet (window u K c β ξ L ε j) := by
  have hu := hs.continuous
  let e := j.1
  let R := min e.2 (β/(4*c))
  let V := fun n : ℕ => {z : Plane × Plane | z.2 ∈ K ∧
    dist (z.1-z.2) (dist z.1 z.2 • (e.1 : Plane)) ≤ dist z.1 z.2*R ∧
    slack u c z.1 z.2 + 1/((n:ℝ)+1) ≤ (1/2+ξ)*ε*dist z.1 z.2}
  have cl (n) : IsClosed (V n) := by
    simp only [V,setOf_and]
    refine IsClosed.inter (hk.preimage continuous_snd) (IsClosed.inter ?_ ?_)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by unfold slack;fun_prop) (by fun_prop)
  have proj (n) : MeasurableSet (Prod.fst '' V n) := by
    obtain ⟨s,h,t⟩ := isSigmaCompact_univ.of_isClosed_subset (cl n) (subset_univ _)
    rw [← t,image_iUnion]
    exact MeasurableSet.iUnion fun i => ((h i).image continuous_fst).measurableSet
  have d (x y : Plane) : dist (x-y) (dist x y • (e.1 : Plane)) =
      dist x y * dist (rayDir x y) (e.1 : Plane) := by
    rw [← rayScale x y,dist_smul₀,Real.norm_of_nonneg dist_nonneg]
  have w : arcRelease u K c β ξ ε j.1 =
      K ∩ (farZone u c β ∩ ⋃ n, Prod.fst '' V n) := by
    ext x
    constructor
    · rintro ⟨a,b,y,m,n,g,l⟩
      obtain ⟨i,k⟩ := exists_nat_one_div_lt (sub_pos.mpr l)
      refine ⟨a,b,mem_iUnion.mpr ⟨i,(x,y),⟨m,?_,?_⟩,rfl⟩⟩
      · change dist (x-y) (dist x y • (e.1 : Plane)) ≤ _
        rw [d];exact mul_le_mul_of_nonneg_left (mem_closedBall.mp g) dist_nonneg
      · exact (le_sub_iff_add_le'.mp k.le)
    · rintro ⟨a,b,h⟩
      obtain ⟨n,⟨x,y⟩,⟨m,t,k⟩,rfl⟩ := mem_iUnion.mp h
      change slack u c x y + 1/((n:ℝ)+1) ≤ (1/2+ξ)*ε*dist x y at k
      have g : slack u c x y < (1/2+ξ)*ε*dist x y := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) k
      have ne : x ≠ y := by intro h; simp [h,slack] at g
      refine ⟨a,b,y,m,ne,mem_closedBall.mpr ?_,g⟩
      change dist (x-y) (dist x y • (e.1 : Plane)) ≤ dist x y * R at t
      rw [d] at t
      exact le_of_mul_le_mul_left t (dist_pos.mpr ne)
  rw [window,w]
  exact (hk.measurableSet.inter ((farMeas u c β).inter (MeasurableSet.iUnion proj))).inter
    ((cellMeas.inter j.2.isCompact.measurableSet).preimage (measurable_id.add_const _))

theorem offsetZero (L : ℝ) : Tendsto (offset L) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (offset L) := by unfold offset pair;fun_prop
  have a : offset L 0 = 0 := by ext i;fin_cases i <;> simp [offset,pair]
  exact a ▸ h.continuousWithinAt (x := 0) (s := Ioi 0)
#print axioms windowMeas
#print axioms offsetZero


