import E2Chart
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def fiberDomain8 (σ : ℝ → Plane) (e : Plane) (W : Set ℝ) (D : ℝ → ℝ)
    (K : Set Plane) (s r : ℝ) :=
  {x : Plane | x 0 ∈ W ∧ |x 1| ≤ D (x 0) ∧ σ (x 0)+x 1 • e ∈ K ∧
    ∀ t ∈ Icc s r, σ (x 0)+x 1 • e-t • e ∉ K}

theorem fiberMeas8 {σ : ℝ → Plane} (mσ : Measurable σ) (e : Plane)
    {W : Set ℝ} (mw : MeasurableSet W) {D : ℝ → ℝ} (mD : Measurable D)
    {K : Set Plane} (hk : IsClosed K) (s r : ℝ) :
    MeasurableSet (fiberDomain8 σ e W D K s r) := by
  let U := {p : Plane | ∀ t ∈ Icc s r, p-t • e ∉ K}
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p h
    change ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc s r, q-t • e ∉ K
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t i
    exact (hk.isOpen_compl.preimage
      (show Continuous (fun z : Plane × ℝ => z.1-z.2 • e) by fun_prop)).eventually_mem
      (show p-t • e ∉ K from h t i)
  have a : Measurable (fun x : Plane => x 0) := by fun_prop
  have b : Measurable (fun x : Plane => σ (x 0)+x 1 • e) := by fun_prop
  exact (mw.preimage a).inter ((measurableSet_le (by fun_prop :
    Measurable (fun x : Plane => |x 1|)) (mD.comp a)).inter
    ((hk.measurableSet.preimage b).inter (op.measurableSet.preimage b)))

theorem fiberScale8 {m η G b R ε a v : ℝ} (hm : 0 < m) (he : 0 < η)
    (hg : 0 < G) (hb : 0 < b) (hr : 0 < R) (hε : 0 < ε) (ha : 0 < a) (hv : 0 ≤ v) :
    ENNReal.ofReal ((1+2*(2*b/(m*a))/(η*G))*(2*(4*ε*R/G))) *
    ENNReal.ofReal (2*a*v) ≤ ENNReal.ofReal ((16*R*(1+4/(m*η)))*ε/G) *
    ENNReal.ofReal ((a+b/G)*v) := by
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (16*R*ε/G)*((a+4/(m*η)*(b/G))*v) := by field_simp;ring
    _ ≤ (16*R*ε/G)*(((1+4/(m*η))*(a+b/G))*v) := by
      gcongr
      linarith [show 0 < 4/(m*η)*a by positivity,show 0 < b/G by positivity]
    _ = _ := by ring
#print axioms fiberMeas8
#print axioms fiberScale8
