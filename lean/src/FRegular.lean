import FSlope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
open scoped Classical

def axisCoord (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (j : Fin 2) (w : ℝ) :=
  axis u K c i w j
def extCoord (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (j : Fin 2) :=
  if h : LipschitzOnWith (2 / margin (codeAt i)).toNNReal (axisCoord u K c i j) (lineS u K c i)
  then Classical.choose h.extend_real else (fun _ => (0:ℝ))
def extAxis (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (w : ℝ) : Plane :=
  WithLp.toLp 2 (fun j => extCoord u K c i j w)
def extStrip (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) (x : Plane) :=
  inTile (lineAt (codeAt i) (x 0) + x 1 • extAxis u K c i (x 0))
def regularStrip (u : Plane → Plane) (K : Set Plane) (c : ℝ) (i : ℕ) :=
  stripBase u K c i ∩ (extStrip u K c i ⁻¹' Kᶜ) ∩ {x | DifferentiableAt ℝ (extStrip u K c i) x}

variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}
theorem axisExtend (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    (∀ j, LipschitzWith (2 / margin (codeAt i)).toNNReal (extCoord u K c i j)) ∧
    EqOn (extStrip u K c i) (strip u K c i) (stripBase u K c i) := by
  have g (j : Fin 2) : LipschitzOnWith (2 / margin (codeAt i)).toNNReal
      (axisCoord u K c i j) (lineS u K c i) :=
    fun x m y n => (PiLp.edist_apply_le (axis u K c i x) (axis u K c i y) j).trans
      (axisLip hu hp hk hv hc eq i m n)
  have t (j : Fin 2) : LipschitzWith (2 / margin (codeAt i)).toNNReal (extCoord u K c i j) ∧
      EqOn (axisCoord u K c i j) (extCoord u K c i j) (lineS u K c i) := by
    rw [extCoord,dite_eq_left (g j)]
    exact Classical.choose_spec (g j).extend_real
  refine ⟨fun j => (t j).1,fun x hx => ?_⟩
  have a : extAxis u K c i (x 0) = axis u K c i (x 0) := by
    ext j
    exact ((t j).2 hx.1).symm
  rw [extStrip,strip,a]

theorem tileBorel : Measurable inTile := by
  have d : Measurable (fun x : Plane => (fun i => ⌊x i⌋) : Plane → Z) := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_countable'
    intro n
    have h : Measurable (fun x : Plane => x i) := (show Continuous (fun x : Plane => x i) by fun_prop).measurable
    simpa only [preimage,mem_singleton_iff,Int.floor_eq_iff,mem_Ico] using
      (h (measurableSet_Ico (a := (n:ℝ)) (b := (n:ℝ)+1)))
  exact measurable_id.sub ((measurable_of_countable shift).comp d)

theorem regularMeas (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    MeasurableSet (regularStrip u K c i) := by
  have a := (chartOnce hu hk hp).1 i
  have m := (hitMeas (rawClosed hu hk.1 c (codeAt i))).snd
  have f := (lineProps (codeAt i)).1
  have j : Measurable (fun x : Plane => x 0) := (show Continuous (fun x : Plane => x 0) by fun_prop).measurable
  have l : Measurable (fun x : Plane => x 1) := (show Continuous (fun x : Plane => x 1) by fun_prop).measurable
  have mb : MeasurableSet (stripBase u K c i) :=
    (a.preimage j).inter ((measurableSet_lt ((f.measurable.dist m.fst).neg.comp j) l).inter
      (measurableSet_lt l ((f.measurable.dist m.snd).comp j)))
  have b : Continuous (extAxis u K c i) := by
    have k := fun j => ((axisExtend hu hp hk hv hc eq i).1 j).continuous
    unfold extAxis
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi k)
  have w : Measurable (extStrip u K c i) :=
    tileBorel.comp ((f.measurable.comp j).add (l.smul (b.measurable.comp j)))
  exact (mb.inter (hk.1.measurableSet.compl.preimage w)).inter (measurableSet_of_differentiableAt ℝ _)

theorem regularArea (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) :
    (∑' i, ∫ x in regularStrip u K c i, |(fderiv ℝ (extStrip u K c i) x).det| *
      (c + (jacobian v (extStrip u K c i x)).det/c)) ≤ outsideGain v c K := by
  have uniq {i j : ℕ} {x y : Plane} (a : x ∈ regularStrip u K c i)
      (b : y ∈ regularStrip u K c j) (e : extStrip u K c i x = extStrip u K c j y) :
      i = j ∧ x = y := by
    rw [(axisExtend hu hp hk hv hc eq i).2 a.1.1,(axisExtend hu hp hk hv hc eq j).2 b.1.1] at e
    exact stripUnique hu hp hk hv hc eq a.1.1 b.1.1 e
  apply gainArea hc hv hk.1 _ _ _ (regularMeas hu hp hk hv hc eq)
  · intro i x h
    exact h.2.hasFDerivAt.hasFDerivWithinAt
  · exact fun _ _ a _ b e => (uniq a b e).2
  · intro i j n
    apply disjoint_left.mpr
    rintro _ ⟨x,a,rfl⟩ ⟨y,b,e⟩
    exact n (uniq a b e.symm).1
  · intro p h
    obtain ⟨i,x,m,rfl⟩ := mem_iUnion.mp h
    exact ⟨m.1.2,fun j => Ico_subset_Icc_self ((tileUnique _).1 j)⟩
#print axioms axisExtend
#print axioms tileBorel
#print axioms regularMeas
#print axioms regularArea

