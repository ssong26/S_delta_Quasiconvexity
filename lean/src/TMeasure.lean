import TChart
import TSecond
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey

def endWeight (S : ℕ → Set ℝ) (L : ℕ → ℝ → Mark) (m : EndIndex → ℝ) : Measure EndIndex :=
  ((Measure.count.prod ((volume : Measure ℝ).prod Measure.count)).restrict
    (activeEnds (firstChart S L))).withDensity
      (fun z => ENNReal.ofReal (‖(bothEnds L z).2‖ * m z))

def endX (u : Plane → Plane) (z : Tor) := X (jacobian u (Quotient.out z))
theorem endX_proj {u : Plane → Plane} {A : Mat} (h : ContDiff ℝ 1 u)
    (p : AffPer A u) (x : Plane) : endX u (proj x) = X (jacobian u x) := by
  have e : proj (Quotient.out (proj x)) = proj x := Quotient.out_eq _
  obtain ⟨n,l⟩ := (show Quotient.out (proj x)-x ∈ range shift from
    QuotientAddGroup.eq_iff_sub_mem.mp e)
  unfold endX
  rw [show Quotient.out (proj x) = x+shift n by rw [l];abel,jacPeriodic h p]

theorem noDoubleCharge {S : ℕ → Set ℝ} {L : ℕ → ℝ → Mark}
    (h : ∀ i, InjOn (L i) (S i))
    (orient : ∀ i x, x ∈ S i → ∀ j y, y ∈ S j → L i x ≠ opposite (L j y))
    {x y : EndIndex} (a : x ∈ activeEnds (firstChart S L)) (b : y ∈ activeEnds (firstChart S L))
    {p q : Plane} {n : Z} (l : bothEnds L x = mark p q)
    (r : bothEnds L y = mark (p+shift n) (q+shift n)) : x = y := by
  exact uniqueEnd h orient a b (l.trans (((markSame _ _ _ _).mpr ⟨n,rfl,rfl⟩).symm.trans r.symm))

def blockPoints (u v : Plane → Plane) (c : ℝ) (K : Set Plane) :=
  {p ∈ cell ∩ K | X (jacobian u p) < c ∧ ∃ S ∈ blocks v c, p ∈ S}

theorem blockZero {u v : Plane → Plane} {K : Set Plane} {c : ℝ}
    (hu : ContDiff ℝ 1 u) (hv : LipschitzWith c.toNNReal v)
    (hc : 0 < c) (eq : EqOn v u K) (σ : Measure Plane) [NullSingletonClass σ] (f : Plane → ℝ) :
    (∫ x in blockPoints u v c K, f x ∂σ) = 0 := by
  unfold blockPoints
  rw [Measure.restrict_eq_zero.mpr ((blockExceptional hu hv hc eq).measure_zero σ),integral_zero_measure]

#print axioms endX_proj
#print axioms noDoubleCharge
#print axioms blockZero


