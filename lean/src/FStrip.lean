import FPay
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

def lineS (u : Plane → Plane) (K : Set Plane) (c : ℝ) :=
  firstChart (lineDomain u K c) (lineMark u K c)
def axis (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (w : ℝ) :=
  let a := endsAt u K c i w
  rayDir a.2 a.1
def imageAxis (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (w : ℝ) :=
  let a := endsAt u K c i w
  rayDir (u a.2) (u a.1)
def radial (u : Plane → Plane) (K : Set Plane) (c : ℝ) (z : EndIndex) :=
  let a := endsAt u K c z.1 z.2.1
  let x := lineAt (codeAt z.1) z.2.1
  if z.2.2 then dist x a.2 else -dist x a.1
def strip (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (x : Plane) :=
  inTile (lineAt (codeAt i) (x 0) + x 1 • axis u K c i (x 0))
def stripBase (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) :=
  {x : Plane | x 0 ∈ lineS u K c i ∧ radial u K c (i,x 0,false) < x 1 ∧
    x 1 < radial u K c (i,x 0,true)}
def stripD (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) :=
  fderivWithin ℝ (strip u K c i) (stripBase u K c i)
def stripPart (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) :=
  {x ∈ stripBase u K c i | strip u K c i x ∉ K ∧
    DifferentiableWithinAt ℝ (strip u K c i) (stripBase u K c i) x}
def edgeM (u v : Plane → Plane) (K : Set Plane) (c : ℝ) (z : EndIndex) :=
  let w := z.2.1
  let S := lineS u K c z.1
  let l := lineAt (codeAt z.1)
  let t := axis u K c z.1
  let b := imageAxis u K c z.1
  let r := radial u K c z
  let J := areaSign 0 (t w) (deriv l w + r • derivWithin t S w)
  let H := areaSign 0 (b w) (derivWithin (v ∘ l) S w + (c*r) • derivWithin b S w)
  c*|J| + (if 0 ≤ areaSign 0 (t w) (deriv l w) then H else -H)

variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}

theorem stripArea (hc : 1 < c) (hv : LipschitzWith c.toNNReal v) (hk : IsClosed K)
    (domain10 : ∀ i, MeasurableSet (stripPart u K c i))
    (inj10 : ∀ i, InjOn (strip u K c i) (stripPart u K c i))
    (dis10 : ∀ i j, i ≠ j → Disjoint (strip u K c i '' stripPart u K c i)
      (strip u K c j '' stripPart u K c j)) :
    (∑' i, ∫ x in stripPart u K c i, |(stripD u K c i x).det| *
      (c + (jacobian v (strip u K c i x)).det/c)) ≤ outsideGain v c K := by
  apply gainArea (by linarith) hv hk _ _ _ domain10 _ inj10 dis10
  · intro p h
    obtain ⟨i,x,m,rfl⟩ := mem_iUnion.mp h
    exact ⟨m.2.1,fun j => Ico_subset_Icc_self ((tileUnique _).1 j)⟩
  · intro i x m
    exact m.2.2.hasFDerivWithinAt.mono fun _ a => a.1

theorem chartOnce (hu : Continuous u) (hk : allowed u c K) (hp : AffPer A u) :
    (∀ i, MeasurableSet (lineS u K c i)) ∧
    InjOn (direction ∘ bothEnds (lineMark u K c)) (activeEnds (lineS u K c)) := by
  have h := lineInput hu hk.1 c
  have j := fun i => (h i).2.2.1
  refine ⟨firstMeas (fun i => (h i).1) (fun i => (h i).2.1) j,
    outerCount (c := c) hp hk.2.1 (uniqueEnd j (orientUnique (fun i => (h i).2.2.2))) ?_⟩
  intro z hz
  obtain ⟨p,q,e,a,b,_⟩ := lineOuter (show z.2.1 ∈ lineDomain u K c z.1 from hz.1)
  unfold bothEnds
  rw [e]
  split
  · exact ⟨q,p,markReverse p q,b⟩
  exact ⟨p,q,rfl,a⟩

#print axioms stripArea
#print axioms chartOnce
