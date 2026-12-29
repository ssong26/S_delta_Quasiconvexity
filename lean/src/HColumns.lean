import HActual
import HChain
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}

def unfolded (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (x : Plane) :=
  lineAt (codeAt i) (x 0) + x 1 • extAxis u K c i (x 0)

theorem unfoldAxis (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    EqOn (extAxis u K c i) (axis u K c i) (lineS u K c i) := by
  intro w m
  ext j
  have g : LipschitzOnWith (2 / margin (codeAt i)).toNNReal
      (axisCoord u K c i j) (lineS u K c i) :=
    fun x a y b => (PiLp.edist_apply_le (axis u K c i x) (axis u K c i y) j).trans
      (axisLip hu hp hk hv hc eq i a b)
  change extCoord u K c i j w = axisCoord u K c i j w
  rw [extCoord,dite_eq_left g]
  exact ((Classical.choose_spec g.extend_real).2 m).symm

theorem axisAE (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    ∀ᵐ w ∂volume, w ∈ lineS u K c i → HasDerivAt (extAxis u K c i)
      (derivWithin (axis u K c i) (lineS u K c i) w) w := by
  let S := lineS u K c i
  have n : ∀ᵐ w ∂volume, ¬(w ∈ S ∧ 𝓝[S ∩ Ioi w] w = ⊥) :=
    ae_iff.mpr (by simpa using (countable_setOfPred_isolated_right_within (s := S)).measure_zero volume)
  filter_upwards [n,ae_all_iff.mpr (fun j =>
    ((axisExtend hu hp hk hv hc eq i).1 j).ae_differentiableAt (μ := volume))] with w h d m
  have acc : NeBot (𝓝[S ∩ Ioi w] w) := ⟨fun e => h ⟨m,e⟩⟩
  have ud : UniqueDiffWithinAt ℝ S w := uniqueDiffWithinAt_iff_accPt.mpr
    (accPt_principal_iff_nhdsWithin.mpr (acc.mono (nhdsWithin_mono _
      (fun _ z => ⟨z.1,ne_of_gt z.2⟩))))
  have df : DifferentiableAt ℝ (extAxis u K c i) w := by
    rw [differentiableAt_piLp]
    exact d
  have e := unfoldAxis hu hp hk hv hc eq i
  have f : HasDerivWithinAt (axis u K c i) (deriv (extAxis u K c i) w) S w :=
    df.hasDerivAt.hasDerivWithinAt.congr (fun _ a => (e a).symm) (e m).symm
  rw [f.derivWithin ud]
  exact df.hasDerivAt

theorem chartColumns {i : ℕ} {w : ℝ} (r : ℝ)
    (d : HasDerivAt (extAxis u K c i) (derivWithin (axis u K c i) (lineS u K c i) w) w)
    (j : extAxis u K c i w = axis u K c i w) :
    let f := unfolded u K c i
    let x := pair w r
    DifferentiableAt ℝ f x ∧
    fderiv ℝ f x e0 = deriv (lineAt (codeAt i)) w + r • derivWithin (axis u K c i) (lineS u K c i) w ∧
    fderiv ℝ f x e1 = axis u K c i w := by
  intro f x
  have dl := (lineDerivative (codeAt i) w).differentiableAt
  have a : DifferentiableAt ℝ (fun y : Plane => y 0) x := by fun_prop
  have b : DifferentiableAt ℝ (fun y : Plane => y 1) x := by fun_prop
  have df : DifferentiableAt ℝ f x :=
    (dl.comp x a).add (b.smul (d.differentiableAt.comp x a))
  refine ⟨df,?_,?_⟩
  · have p : HasDerivAt (fun s => pair s r) e0 w := by
      rw [show (fun s => pair s r) = fun s : ℝ => pair 0 r + s • e0 by
        funext s;ext k;fin_cases k <;> simp [pair,e0]]
      simpa using ((hasDerivAt_id' w).smul_const e0).const_add (pair 0 r)
    exact (df.hasFDerivAt.comp_hasDerivAt (l := f) w p).unique (dl.hasDerivAt.add (d.const_smul r))
  · have p : HasDerivAt (fun s => pair w s) e1 r := by
      rw [show (fun s => pair w s) = fun s : ℝ => pair w 0 + s • e1 by
        funext s;ext k;fin_cases k <;> simp [pair,e1]]
      simpa using ((hasDerivAt_id' r).smul_const e1).const_add (pair w 0)
    rw [← j]
    apply (df.hasFDerivAt.comp_hasDerivAt r p).unique
    change HasDerivAt (fun s : ℝ => lineAt (codeAt i) w + s • extAxis u K c i w) _ r
    simpa using ((hasDerivAt_id' r).smul_const (extAxis u K c i w)).const_add (lineAt (codeAt i) w)
#print axioms unfoldAxis
#print axioms axisAE
#print axioms chartColumns


theorem strictOrientation {a z r : ℝ} {t l d : Plane}
    (m : r ∈ Ioo a z) (n : areaSign 0 t l ≠ 0)
    (h : ∀ s ∈ Icc a z, if 0 ≤ areaSign 0 t l then
      0 ≤ areaSign 0 t (l+s • d) else areaSign 0 t (l+s • d) ≤ 0) :
    areaSign 0 t (l+r • d) ≠ 0 := by
  have f (s : ℝ) : areaSign 0 t (l+s • d) = areaSign 0 t l + s * areaSign 0 t d := by
    simp [areaSign];ring
  intro e
  have j := h a (left_mem_Icc.mpr (m.1.trans m.2).le)
  have k := h z (right_mem_Icc.mpr (m.1.trans m.2).le)
  simp only [f] at j k e
  rcases lt_trichotomy (areaSign 0 t d) 0 with g|g|g
  · split_ifs at j k <;> nlinarith [m.1,m.2]
  · rw [g,mul_zero,add_zero] at e;exact n e
  · split_ifs at j k <;> nlinarith [m.1,m.2]
#print axioms strictOrientation
