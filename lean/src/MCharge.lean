import MPiece
import FArc
import CInt
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

theorem indMeas {F : Set Plane} (k : IsClosed F) {f : Plane → ℝ} (h : ContinuousOn f F) :
    Measurable (F.indicator f) := by
  classical
  rw [← piecewise_eq_indicator]
  exact h.measurable_piecewise continuousOn_const k.measurableSet

theorem indSum {ι : Type*} [Fintype ι] {F : ι → Set Plane} (dj : Pairwise fun i j => Disjoint (F i) (F j))
    (f : ι → Plane → ℝ) {i : ι} {x : Plane} (m : x ∈ F i) : ∑ j, (F j).indicator (f j) x = f i x := by
  rw [Finset.sum_eq_single i,indicator_of_mem m]
  · intro j _ ne
    exact indicator_of_notMem (fun w => disjoint_left.mp (dj ne) w m) _
  · simp

/-- gain density along a piece -/
def Piece.gain (u : Plane → Plane) (c : ℝ) (L : Plane → ℝ) (q : Piece u S P) (w : ℝ) :=
  L (q.g.σ w)*(Y (jacobian u (q.g.σ w))+c)*rayAlpha q.g.σ (tauOut u ∘ q.g.σ) w

set_option maxHeartbeats 1000000 in
theorem Inward.charge (h : Inward u K S c γ P P₀ L) (hγ : 0 ≤ γ) (hA : X A ≤ 1) (hp : AffPer A u)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K) (per : AffPer A v)
    (ms : ∀ i, MeasurableSet (lineS u K c i)) {ι : Type} [Fintype ι] (q : ι → Piece u S P)
    (dj : Pairwise fun i j => Disjoint (q i).F (q j).F) :
    ∃ (ρ : Measure Plane) (len α : Plane → ℝ) (I : Set EndIndex) (p : EndIndex → Plane) (d : EndIndex → ℝ),
      MeasurableSet I ∧ I ⊆ nearOwner (direction ∘ bothEnds (lineMark u K c)) (endX u) c ∧
      Measurable p ∧ Measurable d ∧
      Measurable (fun x => len x*(Y (jacobian u x)+c)*α x) ∧
      Integrable (fun x => len x*(Y (jacobian u x)+c)*α x) ρ ∧
      ρ ≤ Measure.map p (((lineBase u K c).restrict I).withDensity (fun z => ENNReal.ofReal (d z))) ∧
      (∀ᵐ z ∂(lineBase u K c).restrict I, 0 ≤ d z ∧
        (Y (jacobian u (p z))+c)*α (p z)*d z = edgeM u v K c z ∧ 0 ≤ edgeM u v K c z ∧
          len (p z) ≤ ‖(bothEnds (lineMark u K c) z).2‖) ∧
      ∫ x, len x*(Y (jacobian u x)+c)*α x ∂ρ = ∑ i, ∫ w in (q i).T, (q i).gain u c L w := by
  have C := h.crv
  have PS : P ⊆ S := h.PP.trans h.P₀S
  have h1 : ContDiff ℝ 1 u := C.hs.of_le (by simp)
  have mt := (tileMeas (c := c) h1.continuous C.hk.1).fst
  have yc : Continuous (fun x => Y (jacobian u x)) :=
    Yc.comp (jacSmooth h1)
  let len := fun x => ∑ i, (q i).F.indicator (fun x => L (x+shift (q i).n)) x
  let α := fun x => ∑ i, (q i).F.indicator (q i).α x
  have mlen : Measurable len := Finset.measurable_fun_sum _ fun i _ => indMeas (q i).kF
    ((h.cL.mono h.PP).comp (by fun_prop) (fun x m => (q i).EP m))
  have mα : Measurable α := Finset.measurable_fun_sum _ fun i _ => indMeas (q i).kF ((q i).alphaCont C PS)
  have mf : Measurable (fun x => len x*(Y (jacobian u x)+c)*α x) :=
    (mlen.mul (yc.measurable.add_const _)).mul mα
  have hl {i x} (m : x ∈ (q i).F) : len x = L (x+shift (q i).n) := indSum dj (fun i x => L (x+shift (q i).n)) m
  have ha {i x} (m : x ∈ (q i).F) : α x = (q i).α x := indSum dj (fun i => (q i).α) m
  obtain ⟨G,mG,pG,aG⟩ := edgeVersion h1.continuous hp C.hk hv C.cp eq ms
  let p := fun z => (tilePair u K c z).1
  let d := fun z => G z/((Y (jacobian u (p z))+c)*α (p z))
  have md : Measurable d := mG.div (((yc.measurable.add_const _).mul mα).comp mt)
  have pos {i x} (m : x ∈ (q i).F) : 0 < (Y (jacobian u x)+c)*α x := by
    rw [ha m]
    have mE : x+shift (q i).n ∈ (q i).E := m
    have lev := C.lev _ (PS ((q i).EP mE))
    have lev' := lev
    rw [jacPeriodic h1 hp] at lev'
    refine mul_pos (by linarith [(abs_lt.mp (C.n1 _ lev')).1]) ?_
    exact C.alphaPos (q i).m₀ (q i).g (ball_subset_ball (q i).ρr ((q i).par mE))
      (by rw [(q i).back C PS mE];exact PS ((q i).EP mE))
  have pc := fun i => h.pieceCharge hγ hA hp hv eq per ms (q i) md (by
    filter_upwards [aG] with z a m m' e
    change G z/_ = _
    rw [a m e,ha m'])
  let I := ⋃ i, (q i).I K c
  have mI (i) := (q i).Imeas (c := c) h1 C.hk.1 ms
  have dI : Pairwise (Function.onFun Disjoint fun i => (q i).I K c) := fun i j ne =>
    disjoint_left.mpr fun z a b => disjoint_left.mp (dj ne) a.2.1 b.2.1
  have IA : I ⊆ activeEnds (lineS u K c) := iUnion_subset fun i z m => m.1
  have rI : (lineBase u K c).restrict I = allBase.restrict I := by
    rw [baseEq,Measure.restrict_restrict (.iUnion mI),inter_eq_left.mpr IA]
  let ρi := fun i => Measure.map (q i).σ' (volume.restrict (q i).T)
  have cσ (i) : ContinuousOn (q i).g.σ (q i).T := fun w m =>
    ((q i).g.smooth w (ball_subset_ball (q i).ρr ((q i).onT C PS m).2.1)).1.continuousAt.continuousWithinAt
  have aσ (i) : AEMeasurable (q i).σ' (volume.restrict (q i).T) :=
    ((cσ i).sub continuousOn_const).aemeasurable (q i).kT.measurableSet
  have val (i) {w} (m : w ∈ (q i).T) : len ((q i).σ' w)*(Y (jacobian u ((q i).σ' w))+c)*α ((q i).σ' w) =
      (q i).gain u c L w := by
    obtain ⟨_,_,b,e⟩ := (q i).onT C PS m
    rw [hl b,ha b]
    unfold Piece.α
    rw [← jacPeriodic h1 hp ((q i).σ' w) (q i).n]
    unfold Piece.σ' Piece.gain
    rw [sub_add_cancel,e]
  have ig (i) : IntegrableOn ((q i).gain u c L) (q i).T := by
    apply ContinuousOn.integrableOn_compact (q i).kT
    have a : ContinuousOn (fun w => L ((q i).g.σ w)) (q i).T :=
      (h.cL.mono h.PP).comp (cσ i) (fun w m => (q i).EP ((q i).onT C PS m).1)
    have b : ContinuousOn (fun w => Y (jacobian u ((q i).g.σ w))+c) (q i).T :=
      (yc.comp_continuousOn (cσ i)).add continuousOn_const
    exact (a.mul b).mul fun w m => ((q i).alphaAt C PS m).continuousWithinAt
  have iρ (i) : Integrable (fun x => len x*(Y (jacobian u x)+c)*α x) (ρi i) := by
    rw [integrable_map_measure mf.aestronglyMeasurable (aσ i)]
    exact (ig i).congr ((ae_restrict_iff' (q i).kT.measurableSet).mpr (ae_of_all _ fun w m => (val i m).symm))
  refine ⟨∑ i, ρi i,len,α,I,p,d,.iUnion mI,?_,mt,md,mf,integrable_finsetSum_measure.mpr fun i _ => iρ i,?_,?_,?_⟩
  · intro z mz
    obtain ⟨i,m⟩ := mem_iUnion.mp mz
    change endX u (direction (bothEnds (lineMark u K c) z)).1 = c
    rw [tileMark]
    change endX u (proj (tilePair u K c z).1) = c
    rw [endX_proj h1 hp,← jacPeriodic h1 hp _ (q i).n]
    exact C.lev _ (PS ((q i).EP m.2.1))
  · rw [rI,Measure.restrict_iUnion dI mI,withDensity_sum,Measure.map_sum mt.aemeasurable,← Measure.sum_fintype]
    apply Measure.le_iff.mpr
    intro V mV
    rw [Measure.sum_apply _ mV,Measure.sum_apply _ mV]
    exact ENNReal.tsum_le_tsum fun i => (pc i).1 V
  · rw [rI,ae_restrict_iff' (.iUnion mI)]
    filter_upwards [aG,ae_all_iff.mpr fun i => (pc i).2] with z a b mz
    obtain ⟨i,m⟩ := mem_iUnion.mp mz
    have e := b i m
    have w := pos m.2.1
    refine ⟨div_nonneg (pG z) w.le,?_,e,?_⟩
    · change _*(G z/_) = _
      rw [mul_div_cancel₀ _ w.ne',a m.1 e]
    · rw [tileMark]
      change len _ ≤ ‖_-_‖
      rw [hl m.2.1,← dist_eq_norm]
      exact (h.endFacts hγ hp m.1 ((q i).EP m.2.1) m.2.2).2.2
  · rw [integral_finsetSum_measure fun i _ => iρ i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_map (aσ i) mf.aestronglyMeasurable]
    exact setIntegral_congr_fun (q i).kT.measurableSet fun w m => val i m
#print axioms Inward.charge
