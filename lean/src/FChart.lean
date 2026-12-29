import FArc
import Mathlib.Analysis.Convex.StrictConvexBetween
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
abbrev CrossCode := Fin 2 × ℚ × ℕ × Z
abbrev Hit := ℝ × Plane × Plane
def codeAt : ℕ → CrossCode := Classical.choose (exists_surjective_nat CrossCode)
def margin (a : CrossCode) : ℝ := ((a.2.2.1 : ℝ)+1)⁻¹
def lineAt (a : CrossCode) (w : ℝ) : Plane :=
  if a.1 = 0 then pair a.2.1 w else pair w a.2.1
def lineN (a : CrossCode) : Plane →ₗ[ℝ] ℝ where
  toFun p := p a.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem lineProps (a : CrossCode) :
    Continuous (lineAt a) ∧ Function.Injective (lineAt a) ∧ ∀ w, lineN a (lineAt a w) = a.2.1 := by
  rcases a with ⟨i,t,n,m⟩
  fin_cases i
  · refine ⟨by unfold lineAt; simp; unfold pair; fun_prop,fun x y e => ?_,fun _ => rfl⟩
    exact congrArg (fun p : Plane => p 1) e
  · refine ⟨by unfold lineAt; simp; unfold pair; fun_prop,fun x y e => ?_,fun _ => rfl⟩
    exact congrArg (fun p : Plane => p 0) e

def rawHit (u : Plane → Plane) (K : Set Plane) (c : ℝ) (a : CrossCode) : Set Hit :=
  {z | z.2.1 ∈ K ∧ z.2.2 ∈ K ∧ slack u c z.2.1 z.2.2 = 0 ∧
    (a.2.1 : ℝ) + margin a ≤ z.2.1 a.1 ∧ z.2.2 a.1 ≤ (a.2.1 : ℝ) - margin a ∧
    dist z.2.1 (lineAt a z.1) + dist (lineAt a z.1) z.2.2 = dist z.2.1 z.2.2}

def rivals (H : Set Hit) (n : ℕ) : Set (Hit × Hit) :=
  H ×ˢ H ∩ {z | z.1.1 = z.2.1} ∩ {z | dist z.1.2.1 z.1.2.2 ≤ dist z.2.2.1 z.2.2.2} ∩
    {z | ((n:ℝ)+1)⁻¹ ≤ dist z.1 z.2}
def winner (H : Set Hit) := H \ (⋃ n, Prod.fst '' rivals H n)
theorem winnerTop {H : Set Hit} {x y : Hit} (h : x ∈ winner H) (m : y ∈ H)
    (e : x.1 = y.1) (l : dist x.2.1 x.2.2 ≤ dist y.2.1 y.2.2) : x = y := by
  by_contra d
  obtain ⟨n,t⟩ := exists_nat_one_div_lt (dist_pos.mpr d)
  exact h.2 (mem_iUnion.mpr ⟨n,(x,y),⟨⟨⟨⟨h.1,m⟩,e⟩,l⟩,by change ((n:ℝ)+1)⁻¹ ≤ dist x y;simpa only [one_div] using t.le⟩,rfl⟩)
theorem winnerInj (H : Set Hit) : InjOn Prod.fst (winner H) := by
  intro x hx y hy e
  rcases le_total (dist x.2.1 x.2.2) (dist y.2.1 y.2.2) with l|l
  · exact winnerTop hx hy.1 e l
  exact (winnerTop hy hx.1 e.symm l).symm

theorem winnerMeas {H : Set Hit} (h : IsClosed H) : MeasurableSet (winner H) := by
  apply h.measurableSet.diff
  apply MeasurableSet.iUnion
  intro n
  have d : IsClosed (rivals H n) :=
    (((h.prod h).inter (isClosed_eq (by fun_prop) (by fun_prop))).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le continuous_const (by fun_prop))
  obtain ⟨s,k,e⟩ := (isSigmaCompact_univ.of_isClosed_subset d (subset_univ _)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion (fun i => (k i).measurableSet)

variable {u : Plane → Plane} {K : Set Plane} {c : ℝ}
theorem rawClosed (h : Continuous u) (k : IsClosed K) (c : ℝ) (a : CrossCode) :
    IsClosed (rawHit u K c a) := by
  have b := (lineProps a).1
  simp only [rawHit,ofPred_and]
  exact (k.preimage continuous_snd.fst).inter ((k.preimage continuous_snd.snd).inter
    ((isClosed_eq (by unfold slack;fun_prop) continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop)).inter ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) (by fun_prop))))))

def hitAt (H : Set Hit) (w : ℝ) : Hit :=
  Function.invFunOn Prod.fst (winner H) w
theorem hitSpec {H : Set Hit} {w : ℝ} (m : w ∈ Prod.fst '' winner H) :
    hitAt H w ∈ winner H ∧ (hitAt H w).1 = w := by
  exact Function.invFunOn_pos (show ∃ x ∈ winner H, x.1 = w from m)

#print axioms lineProps
#print axioms winnerTop
#print axioms winnerInj
#print axioms winnerMeas
#print axioms rawClosed
#print axioms hitSpec

theorem hitMeas {H : Set Hit} (h : IsClosed H) : Measurable (hitAt H) := by
  have k := winnerMeas h
  have j := winnerInj H
  have a := k.image_of_measurable_injOn measurable_fst j
  intro T m
  let b : Hit := Classical.choice (inferInstance : Nonempty Hit)
  have eq : hitAt H ⁻¹' T = Prod.fst '' (winner H ∩ T) ∪
      ((Prod.fst '' winner H)ᶜ ∩ (fun _ : ℝ => b) ⁻¹' T) := by
    ext w
    by_cases e : w ∈ Prod.fst '' winner H
    · have r := hitSpec e
      constructor
      · intro l
        exact Or.inl ⟨_,⟨r.1,l⟩,r.2⟩
      · rintro (⟨x,⟨mx,tx⟩,g⟩|l)
        · exact (show hitAt H w ∈ T by rw [j r.1 mx (r.2.trans g.symm)];exact tx)
        · exact (l.1 e).elim
    · have d : hitAt H w = b := Function.invFunOn_neg (f := Prod.fst) (s := winner H) e
      have l : w ∉ Prod.fst '' (winner H ∩ T) := fun f => e (image_mono inter_subset_left f)
      simp only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,e,l,d,not_false_eq_true,
        false_or,true_and]
  rw [eq]
  exact ((k.inter m).image_of_measurable_injOn measurable_fst (j.mono inter_subset_left)).union
    (a.compl.inter (measurable_const m))
#print axioms hitMeas

