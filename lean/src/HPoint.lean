import HPull
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}
def areaMass (u v : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (x : Plane) :=
  |(fderiv ℝ (extStrip u K c i) x).det| * (c + (jacobian v (extStrip u K c i x)).det/c)

set_option maxHeartbeats 1600000 in
theorem chartDensity (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (per : AffPer A v) (i : ℕ) :
    ∀ᵐ x ∂volume, x ∈ stripBase u K c i → x ∈ fullStrip u K c i ∧
      areaMass u v K c i x = chartMass u v K c i (x 0) (x 1) := by
  let f := unfolded u K c i
  have pull := nonsingularPull (stripMeas hu hp hk i) (rawContinuous hu hp hk hv hc eq i)
    (rawInjective hu hp hk hv hc eq i) ((hv.ae_differentiableAt (μ := volume)).and tileInterior)
  filter_upwards [pull,aeFirst (axisAE hu hp hk hv hc eq i),
    aeFirst (stripOrientation hu hp hk hv hc eq i),aeFirst (chartChain hu hp hk hv hc eq i)]
    with x pullx dx hx kx m
  let w := x 0
  let r := x 1
  let t := axis u K c i w
  let b := imageAxis u K c i w
  let l := deriv (lineAt (codeAt i)) w
  let d := derivWithin (axis u K c i) (lineS u K c i) w
  have e := unfoldAxis hu hp hk hv hc eq i m.1
  have xeq : pair w r = x := by ext j;fin_cases j <;> rfl
  have cc := chartColumns r (dx m.1) e
  dsimp only at cc
  rw [xeq] at cc
  obtain ⟨df,dw,dt⟩ := cc
  have raw : (w,endsAt u K c i w) ∈ rawHit u K c (codeAt i) := (endsClean m.1.1.1.1).1.1
  have n : areaSign 0 t l ≠ 0 := lineTransverse _ _ _ (scaleBounds raw).2.1
  have nn : areaSign 0 t (l+r • d) ≠ 0 := strictOrientation m.2 n (hx m.1)
  have rev : areaSign 0 (l+r • d) t = -areaSign 0 t (l+r • d) := by unfold areaSign;ring
  have det : (fderiv ℝ f x).det ≠ 0 := by
    unfold f
    rw [opArea,dw,dt,rev]
    exact neg_ne_zero.mpr nn
  obtain ⟨dv,n₀,j⟩ := pullx m df det
  have loc : extStrip u K c i =ᶠ[𝓝 x] fun y => f y + shift n₀ :=
    df.continuousAt.eventually j
  have de := (df.hasFDerivAt.add_const (shift n₀)).congr_of_eventuallyEq loc
  refine ⟨⟨m,de.differentiableAt⟩,?_⟩
  have a : f x = rawPoint u K c i x := by unfold f unfolded rawPoint;rw [e]
  have dv' : DifferentiableAt ℝ v (rawPoint u K c i x) := a ▸ (show DifferentiableAt ℝ v (f x) from dv)
  have s := radialDerivative hv hc eq m dv'
  have z := kx m.1 r m.2 dv'
  have p := densityAt hc s z dw dt
  unfold f at a
  rw [areaMass,de.fderiv,loc.eq_of_nhds,translatedJac per dv,a,p]
  have y := hx m.1 r (Ioo_subset_Icc_self m.2)
  let z' := derivWithin (v ∘ lineAt (codeAt i)) (lineS u K c i) w +
    (c*r) • derivWithin (imageAxis u K c i) (lineS u K c i) w
  change (if 0 ≤ areaSign 0 t l then 0 ≤ areaSign 0 t (l+r • d) else areaSign 0 t (l+r • d) ≤ 0) at y
  change c * |areaSign 0 t (l+r • d)| + (if 0 ≤ areaSign 0 t (l+r • d) then areaSign 0 b z' else -areaSign 0 b z') =
    c * |areaSign 0 t (l+r • d)| + (if 0 ≤ areaSign 0 t l then areaSign 0 b z' else -areaSign 0 b z')
  by_cases j : 0 ≤ areaSign 0 t l
  · rw [ite_eq_left j] at y
    rw [ite_eq_left j,ite_eq_left y]
  · rw [ite_eq_right j] at y
    rw [ite_eq_right j,ite_eq_right (not_le.mpr (lt_of_le_of_ne y nn))]
#print axioms chartDensity
