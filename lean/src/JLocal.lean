import JGlue
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}

def endFloor (u : Plane → Plane) (K : Set Plane) (c : ℝ) (z : EndIndex) : Z :=
  fun j => ⌊(endPair u K c z).1 j⌋

theorem endFloorMeas (h : Continuous u) (k : IsClosed K) (c : ℝ) :
    Measurable (endFloor u K c) := by
  have m : Measurable (endPair u K c) := by
    apply measurable_from_prod_countable_right
    intro i
    apply measurable_from_prod_countable_left
    intro b
    have a := (hitMeas (rawClosed h k c (codeAt i))).snd
    cases b
    · exact a
    · exact a.snd.prodMk a.fst
  have d : Measurable (fun x : Plane => (fun i => ⌊x i⌋) : Plane → Z) := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_countable'
    intro n
    have a : Measurable (fun x : Plane => x i) := (show Continuous (fun x : Plane => x i) by fun_prop).measurable
    simpa only [preimage,mem_singleton_iff,Int.floor_eq_iff,mem_Ico] using
      (a (measurableSet_Ico (a := (n:ℝ)) (b := (n:ℝ)+1)))
  exact d.comp m.fst

set_option maxHeartbeats 2500000 in
theorem chartSpeeds (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K) (per : AffPer A v) :
    ∃ r > (0:ℝ), ∀ j : Patch,
      (∀ x ∈ (j.2 : Set Plane), ∀ y ∈ (j.2 : Set Plane), dist x y ≤ r) →
      ∀ (i : ℕ) (b : Bool),
      let Z' := fun w : ℝ => (i,w,b)
      let S := lineS u K c i ∩ Z' ⁻¹' eligible u K c β j
      let p := fun w => (tilePair u K c (Z' w)).1
      ∃ d : ℝ → ℝ, Measurable d ∧
        (∀ᵐ w ∂volume, w ∈ S → 0 ≤ d w ∧
          ∃ F : Mat, ∃ U y J J' : ℝ,
            Gc c F = Gc c (jacobian u (p w)) ∧
            tangentCost c F = sliceD u c j.1 (p w) (tilePair u K c (Z' w)).2 * U * (y+c) ∧
            U*d w = J ∧ y*J = J' ∧ edgeM u v K c (Z' w) = c*J+J' ∧ 0 ≤ edgeM u v K c (Z' w)) ∧
        ∀ T : Set ℝ, MeasurableSet T → T ⊆ S →
          volume ((crossCoord j.1 ∘ p) '' T) ≤ ∫⁻ w in T, ENNReal.ofReal (d w) := by
  obtain ⟨r,hr,g⟩ := chartExtension hs ha hp hc hk hb hv eq
  refine ⟨r,hr,?_⟩
  intro j small i b Z' S p
  have mz : Measurable Z' := by unfold Z';fun_prop
  let a := endFloor u K c ∘ Z'
  have ma : Measurable a := (endFloorMeas hs.continuous hk.1 c).comp mz
  refine glueSpeeds (S := S) p j.1 (fun w speed => 0 ≤ speed ∧
          ∃ F : Mat, ∃ U y J J' : ℝ,
            Gc c F = Gc c (jacobian u (p w)) ∧
            tangentCost c F = sliceD u c j.1 (p w) (tilePair u K c (Z' w)).2 * U * (y+c) ∧
            U*speed = J ∧ y*J = J' ∧ edgeM u v K c (Z' w) = c*J+J' ∧ 0 ≤ edgeM u v K c (Z' w)) ma ?_
  intro n
  let T := S ∩ {w | a w = n}
  have sub : T ⊆ lineS u K c i := fun _ m => m.1.1
  have lift (w) (m : w ∈ T) : p w + shift n = (endPair u K c (Z' w)).1 := by
    rw [← show a w = n from m.2]
    exact sub_add_cancel _ _
  have arc (w) (m : w ∈ T) : tilePair u K c (Z' w) ∈ arcPairs u K c β j.1 := m.1.2.1.1
  obtain ⟨f,L,lip,he⟩ := g i b n T sub lift (fun w m => (arc w m).1)
    (fun _ m _ k => small _ m.1.2.2 _ k.1.2.2)
  refine ⟨f,L,lip,fun w m l => he w ⟨m,l⟩,?_⟩
  have lf (w) (m : w ∈ T) : f w + shift n = (endPair u K c (Z' w)).1 := by
    rw [he w m];exact lift w m
  filter_upwards [farIdentities hs hp hk hv hc eq per hb sub lf he arc,
    lip.ae_differentiableAt (μ := volume)] with w h df m l
  have k : w ∈ T := ⟨m,l⟩
  have val := h k _ df.hasDerivAt
  rw [he w k] at val
  exact ⟨abs_nonneg _,val⟩
#print axioms endFloorMeas
#print axioms chartSpeeds

