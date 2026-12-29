import HDensity
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}

theorem chordFormula (hv : LipschitzWith c.toNNReal v) (hc : 0 < c)
    (eq : EqOn v u K) {p q x : Plane} (o : outerPair u K c p q)
    (m : x ∈ segment ℝ p q) :
    v x = v p + (c * dist x p) • rayDir (u q) (u p) ∧
    x = p + dist x p • rayDir q p := by
  have e : c*dist p q = dist (u p) (u q) := sub_eq_zero.mp o.2.2.2.1
  have z : deficit v c p q = 0 := by
    rw [deficit,eq o.1,eq o.2.1,← e,mul_pow,sub_self]
  obtain ⟨a,b,ha,hb,s,rfl⟩ := m
  have f : a • p + b • q = p + b • (q-p) := by
    rw [show a = 1-b by linarith,sub_smul,one_smul,smul_sub];abel
  have d : dist (a • p + b • q) p = b*dist q p := by
    rw [f,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,dist_eq_norm]
  rw [d,mul_smul b (dist q p),rayScale]
  refine ⟨?_,f⟩
  rw [mixTight hv hc.le z ha hb s,eq o.1,eq o.2.1,dist_comm q p,
    mul_left_comm c b,e,dist_comm (u p),mul_smul,rayScale,show a = 1-b by linarith,
    sub_smul,one_smul,smul_sub]
  abel

theorem valueOnStrip (hv : LipschitzWith c.toNNReal v) (hc : 0 < c)
    (eq : EqOn v u K) {i : ℕ} {x : Plane} (m : x ∈ stripBase u K c i) :
    v (rawPoint u K c i x) = v (lineAt (codeAt i) (x 0)) +
      (c*x 1) • imageAxis u K c i (x 0) := by
  let p := (endsAt u K c i (x 0)).1
  let q := (endsAt u K c i (x 0)).2
  let l := lineAt (codeAt i) (x 0)
  let y := rawPoint u K c i x
  obtain ⟨o,_,_,a⟩ := rawInfo m
  have j : l ∈ segment ℝ p q := mem_segment_iff_wbtw.mpr
    (dist_add_dist_eq_iff.mp (endsClean m.1.1.1.1).1.1.2.2.2.2.2)
  obtain ⟨f,g⟩ := chordFormula hv hc eq o j
  obtain ⟨b,d⟩ := chordFormula hv hc eq o (openSegment_subset_segment _ _ _ a)
  have t : dist y p = dist l p + x 1 := by
    have z : dist y p • rayDir q p = (dist l p + x 1) • rayDir q p := by
      apply add_left_cancel (a := p)
      rw [← d,add_smul,← add_assoc,← g]
      rfl
    exact smul_left_injective ℝ (show rayDir q p ≠ 0 by
      intro e
      have h := rayUnit o.2.2.1.symm
      change ‖rayDir q p‖ = 1 at h
      simp [e] at h) z
  change v y = v l + (c*x 1) • rayDir (u q) (u p)
  rw [b,f,t,mul_add,add_smul,add_assoc]
#print axioms chordFormula
#print axioms valueOnStrip


theorem radialDerivative (hv : LipschitzWith c.toNNReal v) (hc : 0 < c)
    (eq : EqOn v u K) {i : ℕ} {x : Plane} (m : x ∈ stripBase u K c i)
    (dv : DifferentiableAt ℝ v (rawPoint u K c i x)) :
    fderiv ℝ v (rawPoint u K c i x) (axis u K c i (x 0)) =
      c • imageAxis u K c i (x 0) := by
  let l := lineAt (codeAt i) (x 0)
  let t := axis u K c i (x 0)
  let b := imageAxis u K c i (x 0)
  have df : HasDerivAt (fun r : ℝ => l + r • t) t (x 1) := by
    simpa using ((hasDerivAt_id' (x 1)).smul_const t).const_add l
  have dg : HasDerivAt (fun r : ℝ => v l + (c*r) • b) (c • b) (x 1) := by
    simpa using (((hasDerivAt_id' (x 1)).const_mul c).smul_const b).const_add (v l)
  have d : HasDerivAt (fun r : ℝ => v (l+r • t))
      (fderiv ℝ v (rawPoint u K c i x) t) (x 1) :=
    (show HasFDerivAt v (fderiv ℝ v (rawPoint u K c i x)) (l+x 1 • t) from
      dv.hasFDerivAt).comp_hasDerivAt _ df
  apply d.unique
  apply dg.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds m.2.1 m.2.2] with r a
  exact valueOnStrip hv hc eq (i := i) (x := pair (x 0) r) ⟨m.1,a⟩
#print axioms radialDerivative
