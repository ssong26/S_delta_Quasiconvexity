import JSpeed
import GEndpoint
open Set MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c β : ℝ} {A : Mat}

theorem radialBound (hu : Continuous u) (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c) :
    ∃ D > 0, ∀ (i : ℕ) (w : ℝ), w ∈ lineS u K c i → ∀ j : Bool,
      |radial u K c (i,w,j)| ≤ D := by
  obtain ⟨D,hD,b⟩ := farMargin hu ha hp hc
  refine ⟨D,hD,?_⟩
  intro i w m j
  let p := (endsAt u K c i w).1
  let q := (endsAt u K c i w).2
  let x := lineAt (codeAt i) w
  have raw : (w,p,q) ∈ rawHit u K c (codeAt i) := (endsClean m.1.1.1).1.1
  have a : dist p x + dist x q = dist p q := raw.2.2.2.2.2
  have l : c*dist p q = dist (u p) (u q) := sub_eq_zero.mp raw.2.2.1
  have d : dist p q ≤ D := by
    by_contra! h
    nlinarith [b p q h.le]
  cases j
  · change |-dist x p| ≤ D
    rw [abs_neg,abs_of_nonneg dist_nonneg,dist_comm]
    linarith [dist_nonneg (x := x) (y := q)]
  · change |dist x q| ≤ D
    rw [abs_of_nonneg dist_nonneg]
    linarith [dist_nonneg (x := p) (y := x)]

set_option maxHeartbeats 1600000 in
theorem chartExtension (hs : ContDiff ℝ 1 u) (ha : X A ≤ 1) (hp : AffPer A u)
    (hc : 1 < c) (hk : allowed u c K) (hb : 0 < β)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K) :
    ∃ r > (0:ℝ), ∀ (i : ℕ) (j : Bool) (n : Z) (S : Set ℝ),
      S ⊆ lineS u K c i →
      (∀ w ∈ S, (tilePair u K c (i,w,j)).1 + shift n = (endPair u K c (i,w,j)).1) →
      (∀ w ∈ S, tilePair u K c (i,w,j) ∈ farPairs u K c β) →
      (∀ w ∈ S, ∀ y ∈ S, dist (tilePair u K c (i,w,j)).1 (tilePair u K c (i,y,j)).1 ≤ r) →
      ∃ (f : ℝ → Plane) (L : NNReal), LipschitzWith L f ∧
        ∀ w ∈ S, f w = (tilePair u K c (i,w,j)).1 := by
  obtain ⟨r,hr,g⟩ := endpointLip hs hc hk hb
  obtain ⟨D,hD,b⟩ := radialBound (K := K) hs.continuous ha hp hc
  refine ⟨r,hr,?_⟩
  intro i j n S sub lift far small
  let l := lineAt (codeAt i)
  let d := axis u K c i
  let a := fun w => radial u K c (i,w,j)
  let p := fun w => (tilePair u K c (i,w,j)).1
  let q := fun w => (tilePair u K c (i,w,j)).2
  have cp := one_pos.trans hc
  have ll : LipschitzOnWith 1 (fun w => l w - shift n) S := by
    intro x _ y _
    rw [edist_sub_right]
    exact (lineIso (codeAt i)).lipschitzWith x y
  have dl := (axisLip hs.continuous hp hk hv cp eq i).mono sub
  have k (w) (m : w ∈ S) : p w = l w - shift n + a w • d w := by
    rw [sub_add_eq_add_sub,eq_sub_iff_add_eq]
    exact (lift w m).trans (endChart hv cp eq (sub m) j).2.1
  have ray (w) : (if j then d w else -d w) = rayDir (p w) (q w) := by
    let E := endPair u K c (i,w,j)
    have h : p w-q w = E.1-E.2 := sub_sub_cancel _ _
    rw [rayDir,dist_eq_norm,h,← dist_eq_norm,← rayDir]
    cases j
    · exact (rayFlip _ _).symm
    · rfl
  cases j
  · apply endExtend
    apply g (p := p) (q := q) (a := fun w => -a w) hD.le ll dl.neg _ small
    intro w m
    exact ⟨far w m,ray w,by simpa using k w m,by simpa [a] using b i w (sub m) false⟩
  · apply endExtend
    apply g (p := p) (q := q) (a := a) hD.le ll dl _ small
    exact fun w m => ⟨far w m,ray w,k w m,b i w (sub m) true⟩
#print axioms radialBound
#print axioms chartExtension
