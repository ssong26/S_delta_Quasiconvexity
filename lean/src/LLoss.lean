import LTotal
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Morrey

theorem rayLoss {u : Plane → Plane} {c m : ℝ} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < c) (hm : 0 < m) {η : ℝ} (he : 0 < η) :
    ∃ δ > (0:ℝ), ∀ s ∈ S, ∀ t : Plane, ‖t‖ = 1 → ∀ r ∈ Icc (0:ℝ) δ,
      let ψ := -fderiv ℝ (fun p => X (jacobian u p)) s t
      m ≤ ψ → -Gc c (jacobian u (s+r • t)) ≤ (1+η)*(Y (jacobian u s)+c)*ψ*r := by
  let y := fun s => Y (jacobian u s)+c
  have cy : Continuous y := (Yc.comp (jacSmooth (hs.of_le (by simp)))).add continuous_const
  have yp (s) (h : s ∈ S) : 0 < y s := by unfold y;linarith [(abs_lt.mp (gap s h)).1]
  obtain ⟨d,hd,w⟩ := uniformLevelGrowth (f := fun p => X (jacobian u p)) k
    (fun s h => levelSmooth hs (by rw [lev s h];exact gap s h)) (show 0 < η/2*m by positivity)
  have v : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ∈ S ×ˢ sphere (0:Plane) 1,
      0 < y (z.1+r • z.2) ∧ y (z.1+r • z.2)*(1+η/2) < (1+η)*y z.1 := by
    apply (k.prod (isCompact_sphere (0:Plane) 1)).eventually_forall_of_forall_eventually
    intro z mz
    have p := yp _ mz.1
    have j : Continuous (fun a : ℝ × Plane × Plane => y (a.2.1+a.1 • a.2.2)) := by fun_prop
    have b : Continuous (fun a : ℝ × Plane × Plane =>
      (1+η)*y a.2.1-y (a.2.1+a.1 • a.2.2)*(1+η/2)) := by fun_prop
    filter_upwards [(j.continuousAt (x := (0,z))).eventually (lt_mem_nhds (a := 0)
      (show 0 < y (z.1+(0:ℝ) • z.2) by simpa using p)),
      (b.continuousAt (x := (0,z))).eventually (lt_mem_nhds (a := 0) (by
        simp only [zero_smul,add_zero];nlinarith))] with a x l
    exact ⟨x,sub_pos.mp l⟩
  obtain ⟨b,hb,g⟩ := Metric.eventually_nhds_iff.mp v
  refine ⟨min d b/2,by positivity,?_⟩
  intro s ms t ht r mr ψ hψ
  rw [gcEq,cost,← neg_mul,neg_sub]
  rcases mr.1.eq_or_lt with e|e
  · simp [← e,lev s ms]
  have a : r < d := by linarith [mr.2,min_le_left d b]
  have l := w s ms (s+r • t) (by rw [dist_self_add_left,norm_smul,ht,mul_one,
    Real.norm_eq_abs,abs_of_pos e];exact a) (-t) (by simp [ht]) r ⟨e,a⟩ (-t)
  rw [dist_self,mul_zero,sub_zero,map_neg,neg_neg,smul_neg,add_neg_cancel_right,lev s ms] at l
  obtain ⟨i,j⟩ := g (y := r) (by rw [Real.dist_eq,sub_zero,abs_of_pos e];linarith [mr.2,min_le_right d b])
    (s,t) ⟨ms,by simpa [mem_sphere] using ht⟩
  have h : c-X (jacobian u (s+r • t)) ≤ (1+η/2)*ψ*r := by
    have h₁ : 0 ≤ η*r*(ψ-m) := mul_nonneg (by positivity) (sub_nonneg.mpr hψ)
    unfold ψ at *
    linarith only [h₁,l]
  have p := hm.trans_le hψ
  change y (s+r • t)*(1+η/2) < (1+η)*y s at j
  exact (mul_le_mul_of_nonneg_right h i.le).trans (by
    change _ ≤ (1+η)*y s*ψ*r
    linarith only [mul_le_mul_of_nonneg_right j.le (show 0 ≤ ψ*r by positivity)])
#print axioms rayLoss

