import LTotal
open Set Metric MeasureTheory Filter Topology
noncomputable section
namespace Morrey

def rayMap (σ τ : ℝ → Plane) (x : Plane) := σ (x 0) + x 1 • τ (x 0)

theorem rayJac {σ τ : ℝ → Plane} {w : ℝ} {T V : Plane}
    (a₀ : HasDerivAt σ T w) (d : HasDerivAt τ V w) (r : ℝ) :
    let f := rayMap σ τ
    let x := pair w r
    DifferentiableAt ℝ f x ∧
    (fderiv ℝ f x).det = areaSign 0 T (τ w) + r*areaSign 0 V (τ w) := by
  intro f x
  have dl := a₀.differentiableAt
  have a : DifferentiableAt ℝ (fun y : Plane => y 0) x := by fun_prop
  have b : DifferentiableAt ℝ (fun y : Plane => y 1) x := by fun_prop
  have df : DifferentiableAt ℝ f x :=
    (dl.comp x a).add (b.smul (d.differentiableAt.comp x a))
  refine ⟨df,?_⟩
  have h₀ : fderiv ℝ f x e0 = T + r • V := by
    have p : HasDerivAt (fun s => pair s r) e0 w := by
      rw [show (fun s => pair s r) = fun s : ℝ => pair 0 r + s • e0 by
        funext s;ext k;fin_cases k <;> simp [pair,e0]]
      simpa using ((hasDerivAt_id' w).smul_const e0).const_add (pair 0 r)
    exact (df.hasFDerivAt.comp_hasDerivAt (l := f) w p).unique (a₀.add (d.const_smul r))
  have h₁ : fderiv ℝ f x e1 = τ w := by
    have p : HasDerivAt (fun s => pair w s) e1 r := by
      rw [show (fun s => pair w s) = fun s : ℝ => pair w 0 + s • e1 by
        funext s;ext k;fin_cases k <;> simp [pair,e1]]
      simpa using ((hasDerivAt_id' r).smul_const e1).const_add (pair w 0)

    apply (df.hasFDerivAt.comp_hasDerivAt r p).unique
    change HasDerivAt (fun s : ℝ => σ w + s • τ w) _ r
    simpa using ((hasDerivAt_id' r).smul_const (τ w)).const_add (σ w)

  rw [opArea,h₀,h₁]
  simp [areaSign]
  ring

theorem rayJacBound {σ τ : ℝ → Plane} {w : ℝ} {T V : Plane}
    (a₀ : HasDerivAt σ T w) (d : HasDerivAt τ V w) {r η : ℝ} (hr : 0 ≤ r)
    (h : r*|areaSign 0 V (τ w)| ≤ η*|areaSign 0 T (τ w)|) :
    |(fderiv ℝ (rayMap σ τ) (pair w r)).det| ≤ (1+η)*|areaSign 0 T (τ w)| := by
  rw [(rayJac a₀ d r).2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hr]
  linarith

theorem capSmall {ξ η m M δ : ℝ} (hx : 0 ≤ ξ) (hn : 0 < η) (hm : 0 < m)
    (hM : 0 ≤ M) (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ L ψ : ℝ, 0 ≤ L → L ≤ M → m ≤ ψ →
      depthCap η ξ ε L ψ ≤ δ := by
  let A := (1+η)*(1+2*ξ)*(M+η)
  have p : 0 < A := by unfold A; positivity
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ^2*m/A by positivity)] with ε he
  intro L ψ l u v
  have e := he.1
  have g := hm.trans_le v
  apply Real.sqrt_le_iff.mpr
  refine ⟨hd.le,(div_le_iff₀ g).mpr ?_⟩
  calc
    _ ≤ (1+η)*(1+2*ξ)*ε*(M+η) := by gcongr
    _ = ε*A := by unfold A;ring
    _ ≤ δ^2*m := ((lt_div_iff₀ p).mp he.2).le
    _ ≤ δ^2*ψ := by gcongr
#print axioms rayJac
#print axioms rayJacBound
#print axioms capSmall
