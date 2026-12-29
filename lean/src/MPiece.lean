import MBase
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

/-- a compact piece of `P`, in one chart and one lattice cell -/
structure Piece (u : Plane → Plane) (S P : Set Plane) where
  s₀ : Plane
  m₀ : s₀ ∈ S
  g : ArcChart F[u] s₀
  ρ : ℝ
  m : ℝ
  hρ : 0 < ρ
  hm : 0 < m
  ρr : ρ ≤ g.r
  tr : ∀ w ∈ ball (s₀ g.i) ρ, ∀ y ∈ ball (s₀ g.i) ρ,
      m*|w-y| ≤ |areaSign 0 (tauOut u (g.σ y)) (g.σ w-g.σ y)|
  n : Z
  E : Set Plane
  kE : IsCompact E
  EP : E ⊆ P
  Eb : ∀ x ∈ E, dist x s₀ < ρ
  tile : ∀ x ∈ E, x-shift n ∈ unitTile

namespace Piece
def T (q : Piece u S P) : Set ℝ := (fun x : Plane => x q.g.i) '' q.E
def F (q : Piece u S P) : Set Plane := (fun x => x+shift q.n) ⁻¹' q.E
def σ' (q : Piece u S P) (w : ℝ) := q.g.σ w-shift q.n
def α (q : Piece u S P) (x : Plane) := rayAlpha q.g.σ (tauOut u ∘ q.g.σ) ((x+shift q.n) q.g.i)
def I (K : Set Plane) (c : ℝ) (q : Piece u S P) : Set EndIndex := {z ∈ activeEnds (lineS u K c) |
  (tilePair u K c z).1 ∈ q.F ∧ tilt u c (tilePair u K c z).1 (tilePair u K c z).2 ≤ 0}
theorem back (q : Piece u S P) (h : Curve u K S c) (PS : P ⊆ S) {x : Plane} (m : x ∈ q.E) : q.g.σ (x q.g.i) = x :=
  q.g.back x ((q.Eb x m).trans_le q.ρr) ((h.lev _ (PS (q.EP m))).trans (h.lev _ q.m₀).symm)
theorem par (q : Piece u S P) {x : Plane} (m : x ∈ q.E) : x q.g.i ∈ ball (q.s₀ q.g.i) q.ρ :=
  mem_ball.mpr ((coordDist _ _ q.g.i).trans_lt (q.Eb x m))
theorem kT (q : Piece u S P) : IsCompact q.T := q.kE.image (by fun_prop)
theorem kF (q : Piece u S P) : IsClosed q.F := q.kE.isClosed.preimage (by fun_prop)
theorem onT (q : Piece u S P) (h : Curve u K S c) (PS : P ⊆ S) {w : ℝ} (m : w ∈ q.T) :
    q.g.σ w ∈ q.E ∧ w ∈ ball (q.s₀ q.g.i) q.ρ ∧ q.σ' w ∈ q.F ∧ q.g.σ w q.g.i = w := by
  obtain ⟨x,mx,rfl⟩ := m
  dsimp only
  rw [q.back h PS mx]
  refine ⟨mx,q.par mx,?_,rfl⟩
  unfold σ' F
  rw [q.back h PS mx,mem_preimage,sub_add_cancel];exact mx
theorem alphaAt (q : Piece u S P) (h : Curve u K S c) (PS : P ⊆ S) {w : ℝ} (m : w ∈ q.T) :
    ContinuousAt (rayAlpha q.g.σ (tauOut u ∘ q.g.σ)) w := by
  obtain ⟨a,b,_,_⟩ := q.onT h PS m
  have s := (q.g.smooth w (ball_subset_ball q.ρr b)).1
  have d : ContinuousAt (deriv q.g.σ) w := by
    have := (ContDiffAt.continuousAt_fderiv s (by simp)).clm_apply (continuousAt_const (y := (1:ℝ)))
    exact this
  have t : ContinuousAt (tauOut u ∘ q.g.σ) w := (h.tauAt _ (PS (q.EP a))).comp s.continuousAt
  unfold rayAlpha areaSign
  fun_prop
theorem alphaCont (q : Piece u S P) (h : Curve u K S c) (PS : P ⊆ S) : ContinuousOn q.α q.F := by
  intro x m
  have : ContinuousAt (rayAlpha q.g.σ (tauOut u ∘ q.g.σ)) ((x+shift q.n) q.g.i) :=
    q.alphaAt h PS ⟨x+shift q.n,m,rfl⟩
  exact (ContinuousAt.comp (f := fun x : Plane => (x+shift q.n) q.g.i) this (by fun_prop)).continuousWithinAt
theorem Imeas (q : Piece u S P) (hs : ContDiff ℝ 1 u) (hk : IsClosed K)
    (ms : ∀ i, MeasurableSet (lineS u K c i)) : MeasurableSet (I K c q) := by
  have mt := tileMeas hs.continuous hk c
  have ma : MeasurableSet (activeEnds (lineS u K c)) := by
    have : activeEnds (lineS u K c) = ⋃ i, {z : EndIndex | z.1 = i ∧ z.2.1 ∈ lineS u K c i} := by
      ext z;simp [activeEnds]
    rw [this]
    exact .iUnion fun i => (measurable_fst (measurableSet_singleton i)).inter (measurable_snd.fst (ms i))
  have ct : Measurable (fun z : Plane × Plane => tilt u c z.1 z.2) := by
    have m1 : Measurable (fun z : Plane × Plane => rayDir (u z.1) (u z.2)) := by
      unfold rayDir
      have := hs.continuous
      fun_prop
    have m2 : Measurable (fun z : Plane × Plane => rayDir z.1 z.2) := by
      unfold rayDir;fun_prop
    have m3 : Measurable (fun z : Plane × Plane => fderiv ℝ u z.1 (rayDir z.1 z.2)) := by
      have cc : Continuous (fun z : (Plane →L[ℝ] Plane) × Plane => z.1 z.2) := by fun_prop
      exact cc.measurable.comp (((hs.continuous_fderiv one_ne_zero).measurable.comp measurable_fst).prodMk m2)
    unfold tilt
    exact measurable_const.sub (continuous_inner.measurable.comp (m1.prodMk m3))
  exact ma.inter ((mt.fst q.kF.measurableSet).inter ((ct.comp mt) measurableSet_Iic))
end Piece

set_option maxHeartbeats 1000000 in
theorem Inward.pieceCharge (h : Inward u K S c γ P P₀ L) (hγ : 0 ≤ γ) (hA : X A ≤ 1) (hp : AffPer A u)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K) (per : AffPer A v)
    (ms : ∀ i, MeasurableSet (lineS u K c i)) (q : Piece u S P) {d : EndIndex → ℝ} (md : Measurable d)
    (hd : ∀ᵐ z ∂allBase, z ∈ activeEnds (lineS u K c) → (tilePair u K c z).1 ∈ q.F → 0 ≤ edgeM u v K c z →
      d z = edgeM u v K c z/((Y (jacobian u (tilePair u K c z).1)+c)*q.α (tilePair u K c z).1)) :
    Measure.map q.σ' (volume.restrict q.T) ≤ Measure.map (fun z => (tilePair u K c z).1)
      ((allBase.restrict (q.I K c)).withDensity (fun z => ENNReal.ofReal (d z))) ∧
    ∀ᵐ z ∂allBase, z ∈ q.I K c → 0 ≤ edgeM u v K c z := by
  have C := h.crv
  have PS : P ⊆ S := h.PP.trans h.P₀S
  have h1 : ContDiff ℝ 1 u := C.hs.of_le (by simp)
  have mt := (tileMeas (c := c) h1.continuous C.hk.1).fst
  have mI := q.Imeas (c := c) h1 C.hk.1 ms
  let W := fun (i : ℕ) (j : Bool) (k : Z) => {w : ℝ | (i,w,j) ∈ q.I K c ∧ endFloor u K c (i,w,j) = k}
  have key (i j k) := h.speedPiece hγ hA hp hv eq per q.m₀ q.g q.hρ q.hm q.ρr q.tr q.n k i j (W := W i j k)
    (fun w m => m.1.1) (fun w m => ⟨q.EP m.1.2.1,q.Eb _ m.1.2.1,m.1.2.2⟩) (fun w m => m.2)
  have nn : ∀ᵐ z ∂allBase, z ∈ q.I K c → 0 ≤ edgeM u v K c z := by
    apply baseAe
    intro i j
    have : ∀ᵐ w : ℝ, ∀ k, (w ∈ W i j k → 0 ≤ edgeM u v K c (i,w,j)) := ae_all_iff.mpr fun k => by
      obtain ⟨f,M,_,_,a⟩ := key i j k
      filter_upwards [a] with w a m using (a m).2.1
    filter_upwards [this] with w a m using a _ ⟨m,rfl⟩
  refine ⟨?_,nn⟩
  have cσ : ContinuousOn q.σ' q.T := by
    intro w m
    exact (((q.g.smooth w (ball_subset_ball q.ρr (q.onT C PS m).2.1)).1.continuousAt).sub continuousAt_const).continuousWithinAt
  apply Measure.le_iff.mpr
  intro V mV
  rw [Measure.map_apply_of_aemeasurable (cσ.aemeasurable q.kT.measurableSet) mV,
    Measure.map_apply mt mV,withDensity_apply _ (mt mV),
    Measure.restrict_restrict (mt mV),← lintegral_indicator ((mt mV).inter mI),
    baseInt (md.ennreal_ofReal.indicator ((mt mV).inter mI))]
  let mk (i : ℕ) (j : Bool) : ℝ → EndIndex := fun w => (i,w,j)
  have mm (i j) : Measurable (mk i j) := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  let Q := fun (i : ℕ) (j : Bool) (k : Z) => {w | w ∈ W i j k ∧ (tilePair u K c (i,w,j)).1 ∈ V}
  have mQ (i j k) : MeasurableSet (Q i j k) :=
    (((mm i j) mI).inter (((endFloorMeas h1.continuous C.hk.1 c).comp (mm i j)) (measurableSet_singleton k))).inter
      ((mt.comp (mm i j)) mV)
  choose f M lf ef af using key
  have cov : q.σ' ⁻¹' V ∩ q.T ⊆ ⋃ i, ⋃ j, ⋃ k, f i j k '' Q i j k := by
    rintro w ⟨wV,wT⟩
    obtain ⟨a,b,b',e⟩ := q.onT C PS wT
    obtain ⟨z,mz,ez,tz⟩ := h.endIndex hγ hA hp hv eq (q.EP a) q.n (q.tile _ a)
    obtain ⟨i,x,j⟩ := z
    have mW : x ∈ W i j (endFloor u K c (i,x,j)) := ⟨⟨mz,by rw [ez];exact b',tz⟩,rfl⟩
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨_,x,⟨mW,by rw [ez];exact wV⟩,?_⟩⟩⟩
    rw [ef _ _ _ _ mW]
    unfold endPar
    rw [ez,sub_add_cancel,e]
  rw [Measure.restrict_apply' q.kT.measurableSet]
  refine (measure_mono cov).trans ?_
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
  refine (measure_iUnion_le _).trans ?_
  have eI : (fun w => ((fun z => (tilePair u K c z).1) ⁻¹' V ∩ q.I K c).indicator
      (fun z => ENNReal.ofReal (d z)) (i,w,j)) =
      (⋃ k, Q i j k).indicator (fun w => ENNReal.ofReal (d (i,w,j))) := by
    funext w
    have : ((i,w,j) : EndIndex) ∈ (fun z => (tilePair u K c z).1) ⁻¹' V ∩ q.I K c ↔ w ∈ ⋃ k, Q i j k := by
      simp only [mem_iUnion]
      exact ⟨fun m => ⟨_,⟨m.2,rfl⟩,m.1⟩,fun ⟨k,m⟩ => ⟨m.2,m.1.1⟩⟩
    by_cases m : w ∈ ⋃ k, Q i j k
    · rw [indicator_of_mem m,indicator_of_mem (this.mpr m)]
    · rw [indicator_of_notMem m,indicator_of_notMem (fun x => m (this.mp x))]
  rw [eI,lintegral_indicator (.iUnion fun k => mQ i j k),lintegral_iUnion (fun k => mQ i j k) (by
    intro k k' ne
    exact disjoint_left.mpr fun w a b => ne (a.1.2.symm.trans b.1.2))]
  refine ENNReal.tsum_le_tsum fun k => (speedImage (lf i j k) (mQ i j k)).trans (le_of_eq ?_)
  refine setLIntegral_congr_fun_ae (mQ i j k) ?_
  filter_upwards [af i j k,baseSlice hd i j] with w a b m
  obtain ⟨_,e,g⟩ := a m.1
  rw [g,b m.1.1.1 m.1.1.2.1 e]
  rfl
#print axioms Inward.pieceCharge
