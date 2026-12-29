import GGap
import FSharp
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}
theorem linePacking {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ (p e : Plane), ‖e‖ = 1 → ∀ S : Set ℝ,
      (∀ s ∈ S, p+s • e ∈ cell) →
      ∀ w : ℝ, 0 ≤ w → (∀ s ∈ S, ∀ t ∈ S, s < t → t-s ≤ r → t-s < w) →
      volume S ≤ N * ENNReal.ofReal (2*w) := by
  classical
  obtain ⟨T,_,fin,cov⟩ := compactCell.finite_cover_balls (half_pos hr)
  let I := fin.toFinset
  refine ⟨I.card,?_⟩
  intro p e he S sub w hw gap
  let U := fun z : Plane => {s ∈ S | p+s • e ∈ ball z (r/2)}
  have h : S ⊆ ⋃ z ∈ I, U z := by
    intro s a
    obtain ⟨z,b,l⟩ := mem_iUnion₂.mp (cov (sub s a))
    exact mem_iUnion₂.mpr ⟨z,fin.mem_toFinset.mpr b,a,l⟩
  refine (measure_mono h).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have bound (z) : volume (U z) ≤ ENNReal.ofReal (2*w) := by
    rcases (U z).eq_empty_or_nonempty with a|⟨s,b⟩
    · simp [a]
    have l : U z ⊆ Icc (s-w) (s+w) := by
      intro t d
      have m := dist_triangle (p+s • e) z (p+t • e)
      rw [dist_comm z,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,he,mul_one,
        Real.norm_eq_abs] at m
      have j := abs_le.mp (show |s-t| ≤ r by linarith [mem_ball.mp b.2,mem_ball.mp d.2])
      rcases lt_trichotomy s t with k|k|k
      · have f := gap s b.1 t d.1 k (by linarith)
        exact ⟨by linarith,by linarith⟩
      · exact ⟨by linarith,by linarith⟩
      · have f := gap t d.1 s b.1 k j.2
        exact ⟨by linarith,by linarith⟩
    exact (measure_mono l).trans_eq (by rw [Real.volume_Icc,show s+w-(s-w)=2*w by ring])
  simpa using Finset.sum_le_sum (s := I) (fun z _ => bound z)

theorem baseSeparated (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (hb : 0 < β) :
    ∃ r > (0:ℝ), ∀ (e : Facing) (p : Plane) (s t : ℝ),
      p+s • (e.1 : Plane) ∈ K → p+t • (e.1 : Plane) ∈ Prod.fst '' arcPairs u K c β e →
      s < t → r < t-s := by
  obtain ⟨r,hr,g⟩ := arcCone hs hc hk hb
  refine ⟨r,hr,?_⟩
  rintro e p s t m ⟨⟨y,q⟩,a,h⟩ l
  change y = _ at h
  subst y
  by_contra! j
  apply g e _ q a _ (mem_sphere_zero_iff_norm.mp e.1.property)
    (by rw [dist_self];exact div_nonneg hb.le (by linarith)) _ (sub_pos.mpr l) j
  rw [sub_smul]
  convert m using 1
  abel

theorem sharpLocal (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    ∃ r > (0:ℝ), ∀ (e : Facing) (p q : Plane), (p,q) ∈ arcPairs u K c β e →
      ∀ R : ℝ, 0 < R → (1/2+ξ)*sliceW u K c β e p < R →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : ℝ, |s| ≤ r →
        let x := p+s • (e.1 : Plane)
        x ∈ K → x ∈ cell → X (jacobian u x) ≤ c-β → ∀ y ∈ K, x ≠ y →
        rayDir x y ∈ closedBall (e.1 : Plane) (min e.2 (β/(4*c))) →
        slack u c x y < (1/2+ξ)*ε*dist x y → 0 ≤ s ∧ s < R*ε := by
  obtain ⟨a,ha₀,base⟩ := arcCone hs hc hk hb
  obtain ⟨b,hb₀,D,hD,gap⟩ := releaseGap hs hc hk ha hp hb
  refine ⟨min a b,lt_min ha₀ hb₀,?_⟩
  intro e p q m R hR budget
  have mp : p ∈ K := m.1.2.1
  have cp : 0 < c := by linarith
  have j := base e p q m _ (mem_sphere_zero_iff_norm.mp e.1.property)
    (by rw [dist_self];positivity)
  have hC : 0 < 4*D/β := by positivity
  filter_upwards [sharpSlice hs ha hp hc hk hb hξ hξ' mp e hC hR budget,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show 0 < min (β/2) ((c-1)/2) from lt_min (half_pos hb) (by linarith)))]
    with ε f he small
  intro s l x mx cx dx y my ne arc bad
  have ep : 0 < ε := he
  have z := gap ε ep small e x y cx dx my ne ((mem_closedBall.mp arc).trans (min_le_right _ _))
    (bad.trans_le (mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg))
  have h := thinLayer mp mx l (mul_pos hC ep) (fun t ht k => j t ht (le_min_iff.mp k).1)
    (fun t ht k => z t ht (le_min_iff.mp k).2)
  exact ⟨h.1,f s h.1 h.2.le cx dx y my ne arc bad⟩
#print axioms linePacking
#print axioms baseSeparated
#print axioms sharpLocal

theorem releasePacking (hs : ContDiff ℝ 1 u) (hc : 1 < c) (hk : allowed u c K)
    (ha : X A ≤ 1) (hp : AffPer A u) (hb : 0 < β) :
    ∃ N : ℕ, ∃ D > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (e : Facing) (p : Plane),
      volume {s : ℝ | let x := p+s • (e.1 : Plane)
        x ∈ cell ∧ x ∈ K ∧ X (jacobian u x) ≤ c-β ∧ ∃ q ∈ K, x ≠ q ∧
        dist (rayDir x q) (e.1 : Plane) ≤ β/(4*c) ∧ slack u c x q < ε*dist x q} ≤
        N * ENNReal.ofReal (2*(4*D/β*ε)) := by
  obtain ⟨r,hr,D,hD,g⟩ := releaseGap hs hc hk ha hp hb
  obtain ⟨N,k⟩ := linePacking hr
  refine ⟨N,D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show 0 < min (β/2) ((c-1)/2) from lt_min (half_pos hb) (by linarith)))] with ε ep h
  intro e p
  have he : 0 < ε := ep
  refine k p _ (mem_sphere_zero_iff_norm.mp e.1.property) _ ?_ (4*D/β*ε) (by positivity) ?_
  · exact fun _ m => m.1
  rintro s a t ⟨b,_,d,q,m,n,i,l⟩ st tr
  by_contra! f
  apply g ε he h e _ q b d m n i l _ f tr
  rw [sub_smul]
  convert a.2.1 using 1
  abel
#print axioms releasePacking

