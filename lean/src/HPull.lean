import HColumns
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}
def planePair : ℝ × ℝ ≃ᵐ Plane := MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 _)
theorem planePairMP : MeasurePreserving planePair ((volume : Measure ℝ).prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
theorem planePairEq (w r : ℝ) : planePair (w,r) = pair w r := by ext i;fin_cases i <;> rfl

theorem aeFirst {P : ℝ → Prop} (h : ∀ᵐ w ∂volume, P w) :
    ∀ᵐ x : Plane ∂volume, P (x 0) := by
  have g : ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure ℝ), P z.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [(planePairMP.symm _).quasiMeasurePreserving.ae g] with x hx
  exact hx

theorem aePair {P : Plane → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ w ∂volume, ∀ᵐ r ∂volume, P (pair w r) := by
  have g := Measure.ae_ae_of_ae_prod (planePairMP.quasiMeasurePreserving.ae h)
  simpa only [planePairEq] using g

theorem nonsingularPull {S : Set Plane} (ms : MeasurableSet S)
    {f : Plane → Plane} (cf : Continuous f) (inj : InjOn f S)
    {P : Plane → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, x ∈ S → DifferentiableAt ℝ f x → (fderiv ℝ f x).det ≠ 0 → P (f x) := by
  let N := toMeasurable volume {x | ¬P x}
  have hn : volume N = 0 := (measure_toMeasurable _).trans (ae_iff.mp h)
  let U := S ∩ {x | DifferentiableAt ℝ f x} ∩ f ⁻¹' N
  have mu : MeasurableSet U := (ms.inter (measurableSet_of_differentiableAt ℝ f)).inter
    (cf.measurable (measurableSet_toMeasurable _ _))
  have d : ∀ x ∈ U, HasFDerivWithinAt f (fderiv ℝ f x) U x :=
    fun _ m => m.1.2.hasFDerivAt.hasFDerivWithinAt
  have z := (lintegral_abs_det_fderiv_eq_addHaar_image volume mu d
    (inj.mono (fun _ m => m.1.1))).trans (measure_mono_null (show f '' U ⊆ N by
      rintro _ ⟨x,m,rfl⟩;exact m.2) hn)
  have a := (lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin volume mu d)).mp z
  filter_upwards [(ae_restrict_iff' mu).mp a] with x e m b n
  by_contra l
  have j := e ⟨⟨m,b⟩,subset_toMeasurable volume {y | ¬P y} l⟩
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr n)).ne' j

theorem stripMeas (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (i : ℕ) :
    MeasurableSet (stripBase u K c i) := by
  have a := (chartOnce hu hk hp).1 i
  have m := (hitMeas (rawClosed hu hk.1 c (codeAt i))).snd
  have f := (lineProps (codeAt i)).1
  have j : Measurable (fun x : Plane => x 0) := (show Continuous (fun x : Plane => x 0) by fun_prop).measurable
  have l : Measurable (fun x : Plane => x 1) := (show Continuous (fun x : Plane => x 1) by fun_prop).measurable
  have mb : MeasurableSet (stripBase u K c i) :=
    (a.preimage j).inter ((measurableSet_lt ((f.measurable.dist m.fst).neg.comp j) l).inter
      (measurableSet_lt l ((f.measurable.dist m.snd).comp j)))


  exact mb
theorem rawContinuous (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    Continuous (unfolded u K c i) := by
  have b : Continuous (extAxis u K c i) := by
    have k := fun j => ((axisExtend hu hp hk hv hc eq i).1 j).continuous
    unfold extAxis
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi k)
  have l := (lineProps (codeAt i)).1
  unfold unfolded
  fun_prop
theorem rawInjective (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    InjOn (unfolded u K c i) (stripBase u K c i) := by
  intro x a y b h
  have e : extStrip u K c i x = extStrip u K c i y := congrArg inTile h
  rw [(axisExtend hu hp hk hv hc eq i).2 a,(axisExtend hu hp hk hv hc eq i).2 b] at e
  exact (stripUnique hu hp hk hv hc eq a b e).2
#print axioms planePairMP
#print axioms planePairEq
#print axioms aeFirst
#print axioms aePair
#print axioms nonsingularPull
#print axioms stripMeas
#print axioms rawContinuous
#print axioms rawInjective


theorem tileInterior : ∀ᵐ p : Plane ∂volume,
    ∃ n : Z, ∀ᶠ y in 𝓝 p, inTile y = y + shift n := by
  have a : ∀ᵐ r : ℝ ∂volume, r ∉ range (fun z : ℤ => (z:ℝ)) :=
    ae_iff.mpr (by simpa only [not_not,setOf_mem_eq] using (countable_range (fun z : ℤ => (z:ℝ))).measure_zero volume)
  have b : ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      z.2 ∉ range (fun z : ℤ => (z:ℝ)) := Measure.quasiMeasurePreserving_snd.ae a
  filter_upwards [aeFirst a,(planePairMP.symm _).quasiMeasurePreserving.ae b] with p m k
  have l (j : Fin 2) : p j ∉ range (fun z : ℤ => (z:ℝ)) := by
    fin_cases j
    · exact m
    · exact k
  let n : Z := fun j => ⌊p j⌋
  have g (j : Fin 2) : ∀ᶠ y in 𝓝 p, ⌊y j⌋ = n j := by
    have z : (n j : ℝ) < p j := lt_of_le_of_ne (Int.floor_le _) (fun e => l j ⟨n j,e⟩)
    have t : Continuous (fun y : Plane => y j) := by fun_prop
    filter_upwards [t.continuousAt.eventually (Ioo_mem_nhds z (Int.lt_floor_add_one (p j)))] with y h
    exact Int.floor_eq_iff.mpr ⟨h.1.le,h.2⟩
  refine ⟨-n,?_⟩
  filter_upwards [eventually_all.mpr g] with y h
  rw [inTile,funext h,show shift (-n) = -shift n by ext j;simp [shift],sub_eq_add_neg]

theorem translatedJac (hp : AffPer A v) {x : Plane} (d : DifferentiableAt ℝ v x) (n : Z) :
    jacobian v (x+shift n) = jacobian v x := by
  have dd : HasFDerivAt v (fderiv ℝ v x) (x+shift n-shift n) := by simpa using d.hasFDerivAt
  have g := dd.comp (x+shift n)
    (show HasFDerivAt (fun y => y-shift n) (ContinuousLinearMap.id ℝ Plane) (x+shift n) from
      (hasFDerivAt_id (𝕜 := ℝ) _).sub_const _ )
  have e : v ∘ (fun y => y-shift n) = fun y => v y - action A (shift n) := by
    funext y
    have a := hp (y-shift n) n
    rw [sub_add_cancel] at a
    exact eq_sub_of_add_eq a.symm
  rw [e] at g
  have r := g.fderiv
  simp only [fderiv_sub_const,ContinuousLinearMap.comp_id] at r
  unfold jacobian
  rw [r]
#print axioms tileInterior
#print axioms translatedJac


