import JChart
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}

set_option maxHeartbeats 2200000 in
theorem chartVelocity (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K)
    {i : ℕ} {j : Bool} {S : Set ℝ} (sub : S ⊆ lineS u K c i)
    {p : ℝ → Plane} {n : Fin 2 → ℤ}
    (lifted : ∀ x ∈ S, p x + shift n = (endPair u K c (i,x,j)).1) :
    let W := lineS u K c i
    let l := lineAt (codeAt i)
    let t := axis u K c i
    let b := imageAxis u K c i
    ∀ᵐ w ∂volume, w ∈ S → ∀ P, HasDerivAt p P w →
      let r := radial u K c (i,w,j)
      areaSign 0 (t w) P = areaSign 0 (t w) (deriv l w + r • derivWithin t W w) ∧
      areaSign 0 (b w) (fderiv ℝ u (p w) P) =
        areaSign 0 (b w) (derivWithin (v ∘ l) W w + (c*r) • derivWithin b W w) := by
  intro W l t b
  obtain ⟨k,lip⟩ := imageAxisLip hs.continuous hp hk hv hc eq i
  have ll : LipschitzWith 1 l := (lineIso (codeAt i)).lipschitzWith
  have iso : ∀ᵐ w ∂volume, ¬(w ∈ S ∧ 𝓝[S ∩ Ioi w] w = ⊥) :=
    ae_iff.mpr (by simpa using (countable_setOfPred_isolated_right_within (s := S)).measure_zero volume)
  filter_upwards [iso,(axisLip hs.continuous hp hk hv hc eq i).ae_differentiableWithinAt_of_mem_real,
    lip.ae_differentiableWithinAt_of_mem_real,
    (hv.comp ll).lipschitzOnWith.ae_differentiableWithinAt_of_mem_real (s := W)]
    with w a dt db dv m P d
  have acc : NeBot (𝓝[S ∩ Ioi w] w) := ⟨fun z => a ⟨m,z⟩⟩
  have ud : UniqueDiffWithinAt ℝ S w := uniqueDiffWithinAt_iff_accPt.mpr
    (accPt_principal_iff_nhdsWithin.mpr (acc.mono (nhdsWithin_mono _
      (fun _ z => ⟨z.1,ne_of_gt z.2⟩))))
  have dl : HasDerivAt l (deriv l w) w := (lineDerivative (codeAt i) w).differentiableAt.hasDerivAt
  let r := fun y => radial u K c (i,y,j)
  refine endChain (c := c) (r := r) m ud (hs.differentiable one_ne_zero _) d.hasDerivWithinAt
    (dl.sub_const (shift n)).hasDerivWithinAt ((dt (sub m)).hasDerivWithinAt.mono sub)
    (((dv (sub m)).hasDerivWithinAt.mono sub).sub_const (action A (shift n)))
    ((db (sub m)).hasDerivWithinAt.mono sub)
    (fun y my => (endChart hv hc eq (sub my) j).1) ?_ ?_
  · intro y my
    change p y = l y - shift n + r y • t y
    rw [sub_add_eq_add_sub,eq_sub_iff_add_eq,lifted y my]
    exact (endChart hv hc eq (sub my) j).2.1
  · intro y my
    change u (p y) = v (l y) - action A (shift n) + (c*r y) • b y
    rw [sub_add_eq_add_sub,eq_sub_iff_add_eq,← hp,lifted y my]
    exact (endChart hv hc eq (sub my) j).2.2
#print axioms chartVelocity
