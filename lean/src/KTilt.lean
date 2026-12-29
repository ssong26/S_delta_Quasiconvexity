import KTransverse
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}

def tilt (u : Plane → Plane) (c : ℝ) (s q : Plane) :=
  c-⟪rayDir (u s) (u q),fderiv ℝ u s (rayDir s q)⟫
def levelDir (u : Plane → Plane) (s q : Plane) :=
  fderiv ℝ (fun x => X (jacobian u x)) s (rayDir s q)
def sigmaGraph (u : Plane → Plane) (K S : Set Plane) (c side γ : ℝ) :=
  {z : Plane × Plane | z.1 ∈ S ∧ z.2 ∈ K ∧ z.1 ≠ z.2 ∧ slack u c z.1 z.2 = 0 ∧
    0 ≤ side*levelDir u z.1 z.2 ∧ tilt u c z.1 z.2 ≤ γ}

set_option maxHeartbeats 500000 in
theorem tiltTransverse (hs : ContDiff ℝ ∞ u) (hc : 1 < c)
    (k : IsCompact S) (lev : ∀ s ∈ S, X (jacobian u s) = c)
    (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s))
    (trans : ∀ s ∈ S, ∀ t : Plane, ‖t‖ = 1 → ‖fderiv ℝ u s t‖ = c →
      fderiv ℝ (fun y => X (jacobian u y)) s t ≠ 0) :
    ∃ m > (0:ℝ), ∀ s ∈ S, ∀ q : Plane, s ≠ q → slack u c s q = 0 →
      tilt u c s q ≤ m → m ≤ |levelDir u s q| := by
  let T := S ×ˢ sphere (0:Plane) 1 ×ˢ sphere (0:Plane) 1
  let F := fun p : Plane × Plane × Plane => c-⟪p.2.2,fderiv ℝ u p.1 p.2.1⟫
  let D := fun p : Plane × Plane × Plane => |fderiv ℝ (fun y => X (jacobian u y)) p.1 p.2.1|
  have kt : IsCompact T := k.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have cf : Continuous F := by
    have h := hs.continuous_fderiv (by simp)
    unfold F;fun_prop
  have cp := one_pos.trans hc
  let P := fun (r : ℝ) (p : Plane × Plane × Plane) => F p ≤ r → r ≤ D p
  have v : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ T, P r p := by
    apply kt.eventually_forall_of_forall_eventually
    rintro ⟨s,t,b⟩ ⟨ms,mt,mb⟩
    let p := (s,t,b)
    let o := ((0:ℝ),p)
    have h1 : ‖t‖ = 1 := mem_sphere_zero_iff_norm.mp mt
    have h2 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp mb
    by_cases w : 0 < F p
    · have a : ContinuousAt (fun z : ℝ × Plane × Plane × Plane => F z.2 - z.1) o :=
        (cf.comp continuous_snd).continuousAt.sub continuousAt_fst
      filter_upwards [a.eventually (lt_mem_nhds (show 0 < F p - 0 by linarith))] with x h
      exact fun m => False.elim ((not_lt.mpr m) (sub_pos.mp h))
    have e := real_inner_le_norm b (fderiv ℝ u s t)
    rw [h2,one_mul] at e
    have l := (fderiv ℝ u s).le_opNorm t
    rw [h1,mul_one] at l
    have j := l.trans ((jacOp _).trans (lev _ ms).le)
    change ¬0 < c-⟪b,fderiv ℝ u s t⟫ at w
    have g : 0 < D p := abs_pos.mpr (trans s ms t h1 (by linarith only [w,e,j]))
    have df := (levelSmooth hs (gap s ms)).continuousAt_fderiv one_ne_zero
    have dc : ContinuousAt (fun z : ℝ × Plane × Plane × Plane => D z.2) o := by
      let f := fun y => X (jacobian u y)
      have q : ContinuousAt (fun z : ℝ × Plane × Plane × Plane => fderiv ℝ f z.2.1) o :=
        df.comp (continuous_fst.comp continuous_snd).continuousAt
      exact (q.clm_apply (by fun_prop)).abs
    filter_upwards [(dc.sub continuousAt_fst).eventually (lt_mem_nhds (show 0 < D p - 0 by linarith))]
      with x h
    exact fun _ => (sub_pos.mp h).le
  obtain ⟨m,y,h⟩ := ((v.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  refine ⟨m,h,?_⟩
  intro s a q n tight
  have z := dist_pos.mp ((mul_pos cp (dist_pos.mpr n)).trans_eq (sub_eq_zero.mp tight))
  exact y (s,rayDir s q,rayDir (u s) (u q)) ⟨a,mem_sphere_zero_iff_norm.mpr (rayUnit n),
    mem_sphere_zero_iff_norm.mpr (rayUnit z)⟩
#print axioms tiltTransverse
