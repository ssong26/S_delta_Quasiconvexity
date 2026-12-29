import HOrient
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}

theorem chartBounds {i : ℕ} {w : ℝ} (m : w ∈ lineS u K c i) :
    radial u K c (i,w,false) < 0 ∧ 0 < radial u K c (i,w,true) := by
  have raw : (w,endsAt u K c i w) ∈ rawHit u K c (codeAt i) := (endsClean m.1.1.1).1.1
  obtain ⟨j,_,p,q⟩ := scaleBounds raw
  have z := mul_pos (show 0 < margin (codeAt i) by unfold margin;positivity) (one_pos.trans_le j)
  exact ⟨neg_lt_zero.mpr (z.trans_le p),z.trans_le q⟩

theorem chartChain (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    let S := lineS u K c i
    let l := lineAt (codeAt i)
    let t := axis u K c i
    let b := imageAxis u K c i
    ∀ᵐ w ∂volume, w ∈ S →
      ∀ r ∈ Ioo (radial u K c (i,w,false)) (radial u K c (i,w,true)),
      DifferentiableAt ℝ v (l w + r • t w) →
      fderiv ℝ v (l w + r • t w) (deriv l w + r • derivWithin t S w) =
        derivWithin (v ∘ l) S w + (c*r) • derivWithin b S w := by
  intro S l t b
  obtain ⟨k,lip⟩ := imageAxisLip hu hp hk hv hc eq i
  have ll : LipschitzWith 1 l := (lineIso (codeAt i)).lipschitzWith
  filter_upwards [accumulatingIntervals S (fun w => radial u K c (i,w,false))
    (fun w => radial u K c (i,w,true)),
    (axisLip hu hp hk hv hc eq i).ae_differentiableWithinAt_of_mem_real,
    lip.ae_differentiableWithinAt_of_mem_real,
    (hv.comp ll).lipschitzOnWith.ae_differentiableWithinAt_of_mem_real (s := S)]
    with w h dt db dk m r hr dv
  obtain ⟨a,z⟩ := chartBounds m
  obtain ⟨U,sub,acc,δ,hδ,g⟩ := h m r (lt_min a hr.1) (max_lt z hr.2)
  have ud : UniqueDiffWithinAt ℝ U w :=
    uniqueDiffWithinAt_iff_accPt.mpr (accPt_principal_iff_nhdsWithin.mpr acc)
  have dl : HasDerivAt l (deriv l w) w := (lineDerivative (codeAt i) w).differentiableAt.hasDerivAt
  have df : HasDerivWithinAt (fun y => l y + r • t y)
      (deriv l w + r • derivWithin t S w) U w :=
    dl.hasDerivWithinAt.add (((dt m).hasDerivWithinAt.mono sub).const_smul r)
  have dj : HasDerivWithinAt (fun y => v (l y) + (c*r) • b y)
      (derivWithin (v ∘ l) S w + (c*r) • derivWithin b S w) U w :=
    ((dk m).hasDerivWithinAt.mono sub).add (((db m).hasDerivWithinAt.mono sub).const_smul (c*r))
  have dc := dv.hasFDerivAt.comp_hasDerivWithinAt w df
  apply ud.eq_deriv _ dc
  apply dj.congr
  · intro y my
    exact valueOnStrip hv hc eq (i := i) (x := pair y r)
      ⟨sub my,g y my r right_mem_uIcc r (by simpa using hδ)⟩
  · exact valueOnStrip hv hc eq (i := i) (x := pair w r) ⟨m,hr⟩
#print axioms chartBounds
#print axioms chartChain
