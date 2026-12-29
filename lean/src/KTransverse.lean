import KWitness
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

theorem topVector {u : Plane → Plane} {s t b : Plane} {c : ℝ}
    (hc : 0 < c) (reg : X (jacobian u s) ≤ c) (ht : ‖t‖ = 1) (hb : ‖b‖ = 1)
    (h : ⟪b,fderiv ℝ u s t⟫ = c) : fderiv ℝ u s t = c • b := by
  have k := (fderiv ℝ u s).le_opNorm t
  rw [ht,mul_one] at k
  have l := pow_le_pow_left₀ (norm_nonneg _) (k.trans ((jacOp _).trans reg)) 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have a := norm_sub_sq_real (fderiv ℝ u s t) (c • b)
  rw [real_inner_smul_right,real_inner_comm,h,norm_smul,hb,Real.norm_eq_abs,abs_of_pos hc] at a
  nlinarith [norm_nonneg (fderiv ℝ u s t-c • b)]

set_option maxHeartbeats 1800000 in
theorem transverseLength {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s)) :
    ∃ δ > (0:ℝ), ∀ s ∈ S, ∀ q : Plane, s ≠ q → X (jacobian u q) ≤ c →
      slack u c s q = 0 → m ≤ |fderiv ℝ (fun y => X (jacobian u y)) s (rayDir s q)| →
      δ ≤ dist s q := by
  let T := S ×ˢ sphere (0:Plane) 1 ×ˢ sphere (0:Plane) 1
  have kt : IsCompact T := k.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  let f := fun y => X (jacobian u y)
  let F := fun (r : ℝ × ℝ × ℝ) (p : Plane × Plane × Plane) =>
    ⟪p.2.2,fderiv ℝ u (p.1-r.1 • p.2.1) p.2.1⟫
  let G := fun (r : ℝ) (p : Plane × Plane × Plane) =>
    ⟪p.2.2,bend u (p.1-r • p.2.1) p.2.1⟫
  let D := fun p : Plane × Plane × Plane => |fderiv ℝ f p.1 p.2.1|
  let P := fun (r : ℝ × ℝ × ℝ) (p : Plane × Plane × Plane) =>
    F r p = c → G r.2.1 p ≤ 0 → 0 ≤ G r.2.2 p → m ≤ D p → False
  have a := hs.continuous_fderiv (by simp)
  have b := (contDiff_infty_iff_fderiv.mp hs).2.continuous_fderiv (by simp)
  have h : ∀ᶠ r in 𝓝 (0 : ℝ × ℝ × ℝ), ∀ p ∈ T, P r p := by
    apply kt.eventually_forall_of_forall_eventually
    rintro ⟨s,t,z⟩ ⟨ms,mt,mz⟩
    let p := (s,t,z)
    let o := ((0:ℝ × ℝ × ℝ),p)
    have df : ContinuousAt (fderiv ℝ f) s := (levelSmooth hs (gap s ms)).continuousAt_fderiv one_ne_zero
    have dc : ContinuousAt (fun x : (ℝ × ℝ × ℝ) × Plane × Plane × Plane => D x.2) o := by
      unfold D o p
      have j : ContinuousAt (fun x : (ℝ × ℝ × ℝ) × Plane × Plane × Plane => fderiv ℝ f x.2.1) o :=
        df.comp (continuous_fst.comp continuous_snd).continuousAt
      exact (j.clm_apply (by fun_prop)).abs
    by_cases d : D p < m
    · filter_upwards [dc.eventually (gt_mem_nhds d)] with x hx
      exact fun _ _ _ g => (not_lt.mpr g) hx
    by_cases w : F 0 p = c
    · have h1 : ‖t‖ = 1 := mem_sphere_zero_iff_norm.mp mt
      have h2 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp mz
      have sat := topVector (s := s) hc (lev s ms).le h1 h2 (by simpa [F,p] using w)
      have j : G 0 p ≠ 0 := by
        have u1 := levelBend hs (gap s ms) h1 h2 (by rw [lev s ms];exact sat)
        have y : 0 < D p := hm.trans_le (le_of_not_gt d)
        simp only [D,f,p,u1] at y
        simpa [G,p] using (abs_pos.mp y)
      rcases lt_or_gt_of_ne j with v|v
      · have l : ContinuousAt (fun x : (ℝ × ℝ × ℝ) × Plane × Plane × Plane => G x.1.2.2 x.2) o := by
          unfold G bend;fun_prop
        filter_upwards [l.eventually (gt_mem_nhds v)] with x hx
        exact fun _ _ g _ => (not_lt.mpr g) hx
      · have l : ContinuousAt (fun x : (ℝ × ℝ × ℝ) × Plane × Plane × Plane => G x.1.2.1 x.2) o := by
          unfold G bend;fun_prop
        filter_upwards [l.eventually (lt_mem_nhds v)] with x hx
        exact fun _ g _ _ => (not_lt.mpr g) hx
    · have l : ContinuousAt (fun x : (ℝ × ℝ × ℝ) × Plane × Plane × Plane => F x.1 x.2) o := by
        unfold F;fun_prop
      filter_upwards [l.eventually (isOpen_ne.mem_nhds w)] with x hx
      exact fun g _ _ _ => hx g
  obtain ⟨δ,hd,l⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hd,?_⟩
  intro s ms q n reg tight ang
  by_contra! lt
  obtain ⟨x,mx,y,my,z,mz,e,h1,h2⟩ := chordWitness hs hc n tight (lev s ms).le reg
  have v : dist (x,y,z) (0:ℝ × ℝ × ℝ) < δ := by
    simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,abs_of_pos mx.1,
      abs_of_pos my.1,abs_of_pos mz.1,max_lt_iff]
    exact ⟨mx.2.trans lt,my.2.trans lt,mz.2.trans lt⟩
  have ne := dist_pos.mp ((mul_pos hc (dist_pos.mpr n)).trans_eq (sub_eq_zero.mp tight))
  exact l v (s,rayDir s q,rayDir (u s) (u q)) ⟨ms,mem_sphere_zero_iff_norm.mpr (rayUnit n),
    mem_sphere_zero_iff_norm.mpr (rayUnit ne)⟩ e h1 h2 ang
#print axioms topVector
#print axioms transverseLength
