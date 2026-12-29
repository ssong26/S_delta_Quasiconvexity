import C8Stage
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem eta8 (C : ℝ) : ∀ᶠ η in 𝓝[>] (0:ℝ),
    0 < η ∧ 2*C*η < 1 ∧ 2*C*η+C*((1+4*C)*η)^2/2 ≤ 1/4 := by
  have a : Continuous (fun x : ℝ => 2*C*x) := by fun_prop
  have b : Continuous (fun x : ℝ => 2*C*x+C*((1+4*C)*x)^2/2) := by fun_prop
  have f := (a.continuousAt (x := 0)).eventually (gt_mem_nhds (a := 1) (by norm_num))
  have g := (b.continuousAt (x := 0)).eventually (gt_mem_nhds (a := 1/4) (by norm_num))
  filter_upwards [self_mem_nhdsWithin,f.filter_mono nhdsWithin_le_nhds,
    g.filter_mono nhdsWithin_le_nhds] with x p q w
  exact ⟨p,q,w.le⟩

set_option maxHeartbeats 1800000 in
theorem firstFive8 {u : Plane → Plane} {A : Mat} (hs : ContDiff ℝ ∞ u)
    (ha : X A ≤ 1) (hp : AffPer A u) {a b g₀ r₀ : ℝ} (ha₁ : 1 < a)
    (hg : 0 < g₀) (hr : 0 < r₀)
    (N1 : ∀ c ∈ Icc a b, ∀ p, |X (jacobian u p)-c| < r₀ →
      g₀ ≤ X (jacobian u p)-|Y (jacobian u p)|) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ γ β : ℝ, γ ≤ 1 → β < r₀ →
      ∃ δ > (0:ℝ), ∀ c ∈ Icc a b, ∀ K, allowed u c K →
      (∀ p ∈ K, X (jacobian u p) ≤ c) → ∀ ε ∈ Ioo (0:ℝ) δ,
        let Z := thin8 u c ε C₀
        let g := fun z : Plane × Plane => tilt u c z.1 z.2
        let V := {z ∈ pairs8 u c ε β K | g z < γ ∧ z.1 ∉ Z}
        let h := fun z : Plane × Plane => supportH u c z.1 z.2
        let B1 : Prop := ∀ z ∈ V, Real.sqrt (g z) ≤ C*dist z.1 z.2
        let B2 : Prop := ∀ z ∈ V, ∃ v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
            fderiv ℝ u z.1 v = X (jacobian u z.1) • w ∧
            dist v (rayDir z.1 z.2) + dist w (rayDir (u z.1) (u z.2)) ≤ C*Real.sqrt (g z)
        let B3 : Prop := ∀ z ∈ V, fderiv ℝ (h z) z.1 (rayDir z.1 z.2) = g z ∧
            ‖fderiv ℝ (h z) z.1‖ ≤ C*Real.sqrt (g z)
        let B4 : Prop := ∀ z ∈ V, ∀ x : Plane, dist z.1 z.2/2 ≤ dist x z.2 → ∀ v : Plane,
            fderiv ℝ (fderiv ℝ (h z)) x v v =
              c/dist x z.2*(‖v‖^2-⟪rayDir x z.2,v⟫^2) -
                ⟪rayDir (u z.1) (u z.2),bend u x v⟫ ∧
            ‖bend u x v‖ ≤ C*‖v‖^2 ∧ c/dist x z.2 ≤ 2*c/dist z.1 z.2
        let C8 : Prop := ∀ z ∈ V, ∀ i, g z ∈ bin8 i → ∀ e : Plane, ‖e‖ = 1 →
            dist e (rayDir z.1 z.2) ≤ η*Real.sqrt (dy8 i) →
            (∀ x : Plane, dist x z.1 ≤ η*dy8 i → dy8 i/4 ≤ fderiv ℝ (h z) x e) ∧
            (∀ r ∈ Icc (4*ε*R/dy8 i) (η*dy8 i), z.1-r • e ∉ K)
        B1 ∧ B2 ∧ B3 ∧ B4 ∧ C8 := by
  obtain ⟨N,hN,n⟩ := B1proof hs
  obtain ⟨M,hM,w⟩ := globalBend hs hp
  obtain ⟨R₀,hR,f⟩ := farMargin hs.continuous ha hp ha₁
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop b,
    eventually_ge_atTop (Real.sqrt (2*b)),eventually_ge_atTop (Real.sqrt (12/g₀))]
    with C cn cm cb cs cg
  have cp := hN.trans_le cn
  have big : 12 ≤ g₀*C^2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hg).mp (Real.sqrt_le_iff.mp cg).2
  have W (x) := (w x).trans cm
  filter_upwards [eventually_ge_atTop R₀] with R rr
  filter_upwards [eta8 C] with η e
  intro C₀ c₀ γ β g₁ l
  refine ⟨min ((a-1)/2) (1/16),lt_min (by linarith) (by norm_num),?_⟩
  intro c hc K hk reg ε he Z g V h B1 B2 B3 B4 C8
  have ee := he.1
  obtain ⟨q,t⟩ := lt_min_iff.mp he.2
  have y := hc.1
  have ec : ε < c := by linarith
  have pc : 0 < c := by linarith
  have low (z) (m : z ∈ V) : 4*ε ≤ g z := by
    have d : C₀*Real.sqrt ε < gap8 u c z.1 := lt_of_not_ge m.2.2
    have j : 4*ε ≤ Real.sqrt ε := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    exact (j.trans (by nlinarith [Real.sqrt_nonneg ε] : Real.sqrt ε ≤ C₀*Real.sqrt ε)).trans
      (d.le.trans (gapTilt8 ec _ m.1))
  have b₁ : B1 := fun z m => (n ec reg z m.1 (low z m) (m.2.1.le.trans g₁)).trans
    (mul_le_mul_of_nonneg_right cn dist_nonneg)
  have b₂ : B2 := by
    intro z m
    apply B2proof hs ec hg big cp.le reg z m.1
    apply N1 c hc
    have j : c-β < X (jacobian u z.1) := lt_of_not_ge m.1.1.1.2
    rw [abs_lt];constructor <;> linarith [reg _ m.1.1.1.1.1]
  have b₃ : B3 := fun z m => B3proof hs pc ec reg
    ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hc.2 (by norm_num : (0:ℝ) ≤ 2))).trans cs) z m.1
  refine ⟨b₁,b₂,b₃,fun z m => B4proof hs pc ec W z m.1,?_⟩
  intro z m
  have j : dist z.1 z.2 ≤ R := by
    by_contra! d
    have i := f _ _ (rr.trans d.le)
    have s := m.1.2.2
    unfold slack at s
    nlinarith [dist_nonneg (x := z.1) (y := z.2)]
  exact C8proof hs hk pc (hc.2.trans cb) ee ec (hR.trans_le rr) W e.1 e.2.1 e.2.2
    z m.1 j (b₁ z m) (b₃ z m).2
#print axioms eta8
#print axioms firstFive8
