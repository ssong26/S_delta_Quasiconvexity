import IWindow
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c β ξ : ℝ} {A : Mat}

theorem lineMove (e : Facing) (z r s : ℝ) :
    fromLine e z r = fromLine e z s + (r-s) • (e.1 : Plane) := by
  ext i
  fin_cases i <;> simp [fromLine,pair] <;> ring
theorem lineDist (e : Facing) (z r s : ℝ) :
    dist (fromLine e z r) (fromLine e z s) = |r-s| := by
  rw [lineMove e z r s,dist_self_add_left,norm_smul,Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp e.1.property,mul_one]

theorem twoGaps (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β) (hξ' : ξ < 1/2) :
    ∃ R > (0:ℝ), ∃ C > (0:ℝ),
      (∀ (e : Facing) (p : Plane), p ∈ Prod.fst '' arcPairs u K c β e →
        ∀ t : ℝ, 0 < t → t ≤ R → p-t • (e.1 : Plane) ∉ K) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (e : Facing) (x : Plane), x ∈ arcRelease u K c β ξ ε e →
        ∀ t : ℝ, C*ε ≤ t → t ≤ R → x-t • (e.1 : Plane) ∉ K := by
  obtain ⟨a,h,g⟩ := arcCone hs hc hk hb
  obtain ⟨b,k,C,l,j⟩ := globalGap hs hc hk ha hp hb
  refine ⟨min a b,lt_min h k,C,l,?_,?_⟩
  · rintro e _ ⟨⟨p,q⟩,m,rfl⟩ t ht r
    have cp : 0 < c := by linarith
    exact g e p q m _ (mem_sphere_zero_iff_norm.mp e.1.property)
      (by rw [dist_self];positivity) t ht (le_min_iff.mp r).1
  filter_upwards [j,self_mem_nhdsWithin] with ε z he
  rintro e x ⟨_,w,y,my,n,d,s⟩ t t₀ t₁
  have ep : 0 < ε := he
  exact z e x y w my n ((mem_closedBall.mp d).trans (min_le_right _ _))
    (s.trans_le (mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg)) t t₀ (le_min_iff.mp t₁).2

theorem localWindow {R C : ℝ} (hr : 0 < R) (hc : 0 < C) {j : Patch}
    (small : ∀ x ∈ (j.2 : Set Plane), ∀ y ∈ (j.2 : Set Plane), dist x y ≤ R/2)
    (base : ∀ (e : Facing) (p : Plane), p ∈ Prod.fst '' arcPairs u K c β e →
      ∀ t : ℝ, 0 < t → t ≤ R → p-t • (e.1 : Plane) ∉ K)
    (gap : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (e : Facing) (x : Plane), x ∈ arcRelease u K c β ξ ε e →
      ∀ t : ℝ, C*ε ≤ t → t ≤ R → x-t • (e.1 : Plane) ∉ K)
    {p : Plane} (hit : p ∈ Prod.fst '' arcPairs u K c β j.1) (pj : p ∈ (j.2 : Set Plane)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : ℝ, p+s • (j.1.1 : Plane) ∈ window u K c β ξ (C+1) ε j →
      0 ≤ s ∧ s < C*ε ∧ p ∈ unitTile := by
  obtain ⟨⟨p,q⟩,m,rfl⟩ := hit
  have un := mem_sphere_zero_iff_norm.mp j.1.1.property
  filter_upwards [gap,self_mem_nhdsWithin,(offsetZero (C+1)).eventually (ball_mem_nhds _ (half_pos hr))]
    with ε g ep z
  intro s h
  let x := p+s • (j.1.1 : Plane)
  have a : dist x p = |s| := by unfold x;rw [dist_self_add_left,norm_smul,un,mul_one,Real.norm_eq_abs]
  have w := small _ h.2.2 _ pj
  have b : dist x (x+offset (C+1) ε) < R/2 := by
    rw [dist_self_add_right];simpa only [dist_zero_right] using z
  have t : |s| ≤ R := by
    rw [← a]
    exact (dist_triangle _ _ _).trans ((add_le_add b.le w).trans (by linarith))
  have k : 0 < ε := ep
  obtain ⟨s₀,s₁⟩ := thinLayer m.1.2.1 h.1.1 t (mul_pos hc k)
    (base _ _ ⟨(p,q),m,rfl⟩) (g _ _ h.1)
  refine ⟨s₀,s₁,?_⟩
  intro i
  have d := PiLp.dist_apply_le x p i
  rw [a,Real.dist_eq,abs_of_nonneg s₀] at d
  have y : x i + offset (C+1) ε i ≤ 1 := (h.2.1 i).2
  have o : offset (C+1) ε i = (C+1)*ε := by fin_cases i <;> rfl
  exact ⟨(m.1.1 i).1,by linarith [(abs_le.mp d).1]⟩
#print axioms lineMove
#print axioms lineDist
#print axioms twoGaps
#print axioms localWindow


