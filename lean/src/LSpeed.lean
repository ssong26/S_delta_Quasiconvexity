import LChart
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem nearSlice {S T : Set ℝ} {f : ℝ → ℝ} {k : NNReal} (lip : LipschitzWith k f)
    (ms : MeasurableSet S) (cover : T ⊆ f '' S) :
    volume.restrict T ≤ Measure.map f ((volume.restrict S).withDensity
      (fun w => ENNReal.ofReal |deriv f w|)) := by
  refine Measure.le_iff.mpr ?_
  intro U m
  rw [Measure.restrict_apply m,Measure.map_apply lip.continuous.measurable m,
    withDensity_apply _ (lip.continuous.measurable m),
    Measure.restrict_restrict (lip.continuous.measurable m)]
  refine (measure_mono ?_).trans (sliceSpeed lip ((lip.continuous.measurable m).inter ms))
  rintro y ⟨a,b⟩
  obtain ⟨x,h,rfl⟩ := cover b
  exact ⟨x,⟨a,h⟩,rfl⟩

theorem nearChartSpeed {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}
    (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 1 < c) (eq : EqOn v u K)
    (per : AffPer A v)
    {i : ℕ} {j : Bool} {S : Set ℝ} (sub : S ⊆ lineS u K c i)
    {σ τ : ℝ → Plane} {f : ℝ → ℝ} {n : Fin 2 → ℤ} {k : NNReal} (lip : LipschitzWith k f)
    (lifted : ∀ x ∈ S, σ (f x) + shift n = (endPair u K c (i,x,j)).1)
    (tile : ∀ x ∈ S, σ (f x) = (tilePair u K c (i,x,j)).1)
    (smooth : ∀ x ∈ S, DifferentiableAt ℝ σ (f x)) :
    ∀ᵐ w ∂volume, w ∈ S →
      let p := σ (f w)
      let z : EndIndex := (i,w,j)
      let q := (tilePair u K c z).2
      X (jacobian u p) = c → τ (f w) = rayDir p q →
      fderiv ℝ u p (rayDir p q) = c • rayDir (u p) (u q) →
      (Y (jacobian u p)+c)*rayAlpha σ τ (f w)*|deriv f w| = edgeM u v K c z ∧
        0 ≤ edgeM u v K c z := by
  filter_upwards [nearIdentities hs hp hk hv hc eq per sub (p := σ ∘ f) lifted tile,
    lip.ae_differentiableAt (μ := volume)] with w h d m p z q l a b
  have e : HasDerivAt (σ ∘ f) (deriv f w • deriv σ (f w)) w :=
    (smooth w m).hasDerivAt.scomp w d.hasDerivAt
  obtain ⟨g,v₀⟩ := h m _ e l b
  have j₀ : areaSign 0 (rayDir p q) (deriv f w • deriv σ (f w)) =
      -(areaSign 0 (deriv σ (f w)) (τ (f w))*deriv f w) := by
    rw [a];simp [areaSign];ring
  refine ⟨?_,v₀⟩
  change (Y (jacobian u p)+c)*|areaSign 0 (rayDir p q) (deriv f w • deriv σ (f w))| = _ at g
  rw [j₀,abs_neg,abs_mul,← mul_assoc] at g
  exact g
#print axioms nearSlice
#print axioms nearChartSpeed
