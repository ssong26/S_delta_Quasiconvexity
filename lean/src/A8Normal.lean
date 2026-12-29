import A8Tube
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey
theorem closestNormal8 {f : Plane → ℝ} {p s : Plane} (hs : ContDiffAt ℝ 2 f s)
    (n : 0 < ‖fderiv ℝ f s‖) (cl : ∀ z, f z = f s → dist p s ≤ dist p z) :
    areaSign 0 (grad f s) (p-s) = 0 := by
  obtain ⟨i,σ,U,I,o,m,j,g,b⟩ := gammaGraph hs n
  obtain ⟨t,e⟩ := b s m rfl
  let T := deriv σ (s i)
  have d : HasDerivAt σ T (s i) := ((g _ t).1.differentiableAt (by norm_num)).hasDerivAt
  have nz : T ≠ 0 := by
    let l := fun x : Plane => x i
    have h : DifferentiableAt ℝ l (σ (s i)) := by unfold l; fun_prop
    have z : HasDerivAt (l ∘ σ) 1 (s i) :=
      (hasDerivAt_id' _).congr_of_eventuallyEq (by
        filter_upwards [j.mem_nhds t] with r a;exact (g _ a).2.1)
    have w := (h.hasFDerivAt.comp_hasDerivAt _ d).unique z
    intro q;rw [q,map_zero] at w;exact zero_ne_one w
  have a : ⟪grad f s,T⟫ = 0 := by
    have h : DifferentiableAt ℝ f (σ (s i)) := e.symm ▸ hs.differentiableAt (by norm_num)
    have z : HasDerivAt (f ∘ σ) 0 (s i) :=
      (hasDerivAt_const _ (f s)).congr_of_eventuallyEq (by
        filter_upwards [j.mem_nhds t] with r l;exact (g _ l).2.2)
    have w := (h.hasFDerivAt.comp_hasDerivAt _ d).unique z
    rw [e] at w
    rw [ev];exact w
  have l : IsLocalMin (fun r => ⟪p-σ r,p-σ r⟫) (s i) := by
    filter_upwards [j.mem_nhds t] with r y
    change ⟪p-σ (s i),p-σ (s i)⟫ ≤ ⟪p-σ r,p-σ r⟫
    rw [e,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← dist_eq_norm,← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (cl _ (g _ y).2.2) _
  have w := l.hasDerivAt_eq_zero ((d.const_sub p).inner ℝ (d.const_sub p))
  simp only [e,inner_neg_left,inner_neg_right,real_inner_comm T (p-s)] at w
  have y : ⟪p-s,T⟫ = 0 := by rw [real_inner_comm]; linarith
  have z : areaSign 0 (grad f s) (p-s) • T = 0 := by
    ext k
    simp only [dot] at a y
    fin_cases k <;> simp only [areaSign,PiLp.zero_apply,sub_zero,PiLp.smul_apply,smul_eq_mul,Fin.zero_eta,Fin.mk_one]
    · linear_combination (p-s) 1 * a - (grad f s) 1 * y
    · linear_combination (grad f s) 0 * y - (p-s) 0 * a
  exact (smul_eq_zero.mp z).resolve_right nz
#print axioms closestNormal8

