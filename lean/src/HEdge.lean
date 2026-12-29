import HFubini
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}

theorem areaNN (hv : LipschitzWith c.toNNReal v) (hc : 0 < c)
    (u : Plane → Plane) (K : Set Plane) (i : ℕ) (x : Plane) : 0 ≤ areaMass u v K c i x := by
  unfold areaMass
  apply mul_nonneg (abs_nonneg _)
  generalize extStrip u K c i x = p
  rw [← xyDet]
  have l := (jacBound hv p).trans_eq (Real.coe_toNNReal _ hc.le)
  have z := Xnn (jacobian v p)
  have y : -c ≤ Y (jacobian v p) := by
    unfold X at l
    unfold Y
    linarith [(nn (jacobian v p)).1]
  have a := (le_div_iff₀ hc).mpr (show -c*c ≤ X (jacobian v p)*Y (jacobian v p) by
    nlinarith [mul_le_mul_of_nonneg_left y z])
  linarith

theorem edgePositive (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (per : AffPer A v) (i : ℕ) :
    ∀ᵐ w ∂volume, w ∈ lineS u K c i → ∀ j : Bool, 0 ≤ edgeM u v K c (i,w,j) := by
  filter_upwards [aePair (chartDensity hu hp hk hv hc eq per i)] with w h m
  let f := chartMass u v K c i w
  let a := radial u K c (i,w,false)
  let b := radial u K c (i,w,true)
  have l : a < b := (chartBounds m).1.trans (chartBounds m).2
  have cf : Continuous f := by
    unfold f chartMass radialMass
    dsimp only
    split_ifs <;> unfold areaSign <;> fun_prop
  have e : (fun r => max 0 (f r)) =ᵐ[volume.restrict (Icc a b)] f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [h] with r j mr
    exact max_eq_right ((areaNN hv hc u K i _).trans_eq (j ⟨m,mr⟩).2)
  have p := Measure.eqOn_Icc_of_ae_eq volume l.ne e (continuous_const.max cf).continuousOn cf.continuousOn
  have z (r) (k : r ∈ Icc a b) : 0 ≤ f r := le_max_left 0 (f r) |>.trans_eq (p k)
  rintro (_|_)
  · exact z a (left_mem_Icc.mpr l.le)
  · exact z b (right_mem_Icc.mpr l.le)

theorem derivRep {S : Set ℝ} {f : ℝ → Plane} {k : NNReal} (hf : LipschitzOnWith k f S) :
    ∃ g : ℝ → Plane, Measurable g ∧ ∀ᵐ w ∂volume, w ∈ S → derivWithin f S w = g w := by
  have h (j : Fin 2) : LipschitzOnWith k (fun w => f w j) S :=
    fun x a y b => (PiLp.edist_apply_le (f x) (f y) j).trans (hf a b)
  choose q l e using (fun j => (h j).extend_real)
  let F := fun x => WithLp.toLp 2 (fun j => q j x)
  have he (x) (m : x ∈ S) : f x = F x := by ext j;exact e j m
  refine ⟨deriv F,measurable_deriv F,?_⟩
  have n : ∀ᵐ w ∂volume, ¬(w ∈ S ∧ 𝓝[S ∩ Ioi w] w = ⊥) :=
    ae_iff.mpr (by simpa using (countable_setOfPred_isolated_right_within (s := S)).measure_zero volume)
  filter_upwards [n,ae_all_iff.mpr (fun j => (l j).ae_differentiableAt (μ := volume))] with w a d m
  have acc : NeBot (𝓝[S ∩ Ioi w] w) := ⟨fun z => a ⟨m,z⟩⟩
  have ud : UniqueDiffWithinAt ℝ S w := uniqueDiffWithinAt_iff_accPt.mpr
    (accPt_principal_iff_nhdsWithin.mpr (acc.mono (nhdsWithin_mono _
      (fun _ z => ⟨z.1,ne_of_gt z.2⟩))))
  have df : DifferentiableAt ℝ F w := by rw [differentiableAt_piLp];exact d
  exact (df.hasDerivAt.hasDerivWithinAt.congr he (he w m)).derivWithin ud
#print axioms areaNN
#print axioms edgePositive
#print axioms derivRep

set_option maxHeartbeats 1200000 in
theorem edgeMeasurable (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) (j : Bool) :
    AEMeasurable (fun w => ENNReal.ofReal
      (dist (endsAt u K c i w).1 (endsAt u K c i w).2 * edgeM u v K c (i,w,j)))
      (volume.restrict (lineS u K c i)) := by
  let a := codeAt i
  let S := lineS u K c i
  let l := lineAt a
  let t := axis u K c i
  let b := imageAxis u K c i
  let r := fun w => radial u K c (i,w,j)
  let dist₀ := fun w => dist (endsAt u K c i w).1 (endsAt u K c i w).2
  have m : Measurable (endsAt u K c i) := (hitMeas (rawClosed hu hk.1 c a)).snd
  have ml : Measurable l := (lineProps a).1.measurable
  have mt : Measurable t := by
    change Measurable (fun w => (dist (endsAt u K c i w).2 (endsAt u K c i w).1)⁻¹ •
      ((endsAt u K c i w).2 - (endsAt u K c i w).1))
    exact (m.snd.dist m.fst).inv.smul (m.snd.sub m.fst)
  have mb : Measurable b := by
    have y := hu.measurable.comp m.snd
    have x := hu.measurable.comp m.fst
    exact (y.dist x).inv.smul (y.sub x)
  have mr : Measurable r := by
    cases j
    · exact (ml.dist m.fst).neg
    · exact ml.dist m.snd
  have md : Measurable dist₀ := m.fst.dist m.snd
  obtain ⟨k,lip⟩ := imageAxisLip hu hp hk hv hc eq i
  obtain ⟨dt,mt',et⟩ := derivRep (axisLip hu hp hk hv hc eq i)
  obtain ⟨db,mb',eb⟩ := derivRep lip
  obtain ⟨dl,ml',el⟩ := derivRep ((hv.comp (lineIso a).lipschitzWith).lipschitzOnWith (s := S))
  let J := fun w => areaSign 0 (t w) (deriv l w + r w • dt w)
  let H := fun w => areaSign 0 (b w) (dl w + (c*r w) • db w)
  let B := fun w => areaSign 0 (t w) (deriv l w)
  have ac : Continuous (fun z : Plane × Plane => areaSign 0 z.1 z.2) := by unfold areaSign;fun_prop
  have mj : Measurable J := ac.measurable.comp (mt.prodMk ((measurable_deriv l).add (mr.smul mt')))
  have mh : Measurable H := ac.measurable.comp (mb.prodMk (ml'.add ((measurable_const.mul mr).smul mb')))
  have mg : Measurable B := ac.measurable.comp (mt.prodMk (measurable_deriv l))
  have mm : Measurable (fun w => ENNReal.ofReal (dist₀ w *
      (c*|J w| + if 0 ≤ B w then H w else -H w))) :=
    (md.mul ((measurable_const.mul (continuous_abs.measurable.comp mj)).add
      (Measurable.ite (measurableSet_le measurable_const mg) mh mh.neg))).ennreal_ofReal
  apply mm.aemeasurable.congr
  apply (ae_restrict_iff' ((chartOnce hu hk hp).1 i)).mpr
  filter_upwards [et,eb,el] with w x y z h
  unfold edgeM
  dsimp only
  rw [x h,y h,z h]
#print axioms edgeMeasurable

