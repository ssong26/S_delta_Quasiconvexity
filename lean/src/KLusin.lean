import KSecond
import Mathlib.MeasureTheory.Measure.Regular
open Set MeasureTheory Filter Topology Metric
noncomputable section
namespace Morrey

theorem graphLusin {ρ : Measure Plane} [IsFiniteMeasure ρ] {A : Set Plane}
    (ma : MeasurableSet A) {L : Plane → ℝ} (ml : Measurable L)
    {ε : ENNReal} (he : ε ≠ 0) :
    ∃ P ⊆ A, IsCompact P ∧ ContinuousOn L P ∧ ρ (A \ P) < ε := by
  let f := fun x => (x,L x)
  let G := {z : Plane × ℝ | z.1 ∈ A ∧ L z.1 = z.2}
  have mg : MeasurableSet G := (ma.preimage measurable_fst).inter
    (measurableSet_eq_fun (ml.comp measurable_fst) measurable_snd)
  have mf : Measurable f := measurable_id.prodMk ml
  obtain ⟨T,sub,k,b⟩ := mg.exists_isCompact_sdiff_lt (measure_ne_top (ρ.map f) _) he
  rw [Measure.map_apply mf (mg.diff k.measurableSet)] at b
  refine ⟨Prod.fst '' T,?_,k.image continuous_fst,?_,?_⟩
  · rintro _ ⟨z,m,rfl⟩
    exact (sub m).1
  · apply continuousOn_iff_isClosed.mpr
    intro B mb
    refine ⟨Prod.fst '' (T ∩ Prod.snd ⁻¹' B),
      ((k.inter_right (mb.preimage continuous_snd)).image continuous_fst).isClosed,?_⟩
    ext x
    constructor
    · rintro ⟨h,⟨z,m,rfl⟩⟩
      exact ⟨⟨z,⟨m,show z.2 ∈ B by rw [← (sub m).2];exact h⟩,rfl⟩,z,m,rfl⟩
    · rintro ⟨⟨z,⟨m,h⟩,rfl⟩,a⟩
      exact ⟨show L z.1 ∈ B by rw [(sub m).2];exact h,a⟩
  · refine lt_of_le_of_lt (measure_mono ?_) b
    exact fun x h => ⟨⟨h.1,rfl⟩,fun m => h.2 ⟨f x,m,rfl⟩⟩

theorem lengthLusin {ρ : Measure Plane} [IsFiniteMeasure ρ] {G : Set (Plane × Plane)}
    (k : IsCompact G) {B : Set Plane} (mb : MeasurableSet B) {ε : ENNReal} (he : ε ≠ 0) :
    let L := peak ((fun z : Plane × Plane => (z.1,dist z.1 z.2)) '' G)
    ∃ P ⊆ (Prod.fst '' G) \ B, IsCompact P ∧ ContinuousOn L P ∧
      ρ (((Prod.fst '' G) \ B) \ P) < ε ∧
      ∀ p ∈ P, (∃ q, (p,q) ∈ G ∧ dist p q = L p) ∧ ∀ q, (p,q) ∈ G → dist p q ≤ L p := by
  intro L
  let H := (fun z : Plane × Plane => (z.1,dist z.1 z.2)) '' G
  have kh : IsCompact H := k.image (by fun_prop)
  have ml : Measurable L := (peakUSC kh (by rintro _ ⟨z,_,rfl⟩;exact dist_nonneg)).measurable
  obtain ⟨P,sub,a,b,d⟩ := graphLusin (ρ := ρ) ((k.image continuous_fst).measurableSet.diff mb) ml he
  refine ⟨P,sub,a,b,d,?_⟩
  intro p m
  obtain ⟨⟨x,q⟩,g,rfl⟩ := (sub m).1
  obtain ⟨l,h⟩ := peakAt kh (x := x) ⟨(x,dist x q),⟨(x,q),g,rfl⟩,rfl⟩
  obtain ⟨⟨y,r⟩,n,e⟩ := l
  have j : y = x := congrArg Prod.fst e
  subst y
  exact ⟨⟨r,n,congrArg Prod.snd e⟩,fun z t => h _ ⟨(x,z),t,rfl⟩⟩
#print axioms graphLusin
#print axioms lengthLusin

