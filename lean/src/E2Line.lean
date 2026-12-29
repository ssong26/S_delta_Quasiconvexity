import E2Area
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem lineLength8 {S : Set ℝ} {D r s : ℝ} (hd : 0 ≤ D) (hr : 0 < r) (hs : 0 < s)
    (bound : ∀ x ∈ S, |x| ≤ D)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x ≤ r → y-x < s) :
    volume S ≤ ENNReal.ofReal ((1+2*D/r)*(2*s)) := by
  classical
  let N := ⌊2*D/r⌋₊
  let I := Finset.range (N+1)
  let A := fun n : ℕ => {x ∈ S | (n:ℝ)*r ≤ x+D ∧ x+D < (n+1:ℝ)*r}
  have cover : S ⊆ ⋃ n ∈ I, A n := by
    intro x i
    obtain ⟨a,b⟩ := abs_le.mp (bound x i)
    let n := ⌊(x+D)/r⌋₊
    have l : n ≤ N := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hr.le)
    refine mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le l),i,?_,?_⟩
    · exact (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (by linarith) hr.le))
    · exact (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have cost (n : ℕ) : volume (A n) ≤ ENNReal.ofReal (2*s) := by
    rcases (A n).eq_empty_or_nonempty with z|⟨x,i,a,b⟩
    · simp [z]
    have u : A n ⊆ Icc (x-s) (x+s) := by
      rintro y ⟨j,l,k⟩
      rcases le_total x y with e|e
      · have h := sep x i y j e (by linarith)
        constructor <;> linarith
      · have h := sep y j x i e (by linarith)
        constructor <;> linarith
    exact (measure_mono u).trans_eq (by rw [Real.volume_Icc];congr 1;ring)
  refine (measure_mono cover).trans ((measure_biUnion_finset_le I A).trans
    ((Finset.sum_le_sum (fun i _ => cost i)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (show 0 ≤ 1+2*D/r by positivity)]
  apply mul_le_mul_of_nonneg_right _ zero_le
  simp only [I,Finset.card_range,← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  exact add_le_add_right (Nat.floor_le (by positivity)) _

theorem fixedLine8 {K : Set Plane} (p e : Plane) {D r s : ℝ}
    (hd : 0 ≤ D) (hr : 0 < r) (hs : 0 < s)
    {S : Set ℝ} (bound : ∀ x ∈ S, |x| ≤ D)
    (mem : ∀ x ∈ S, p+x • e ∈ K)
    (exit : ∀ x ∈ S, ∀ t ∈ Icc s r, p+x • e-t • e ∉ K) :
    volume S ≤ ENNReal.ofReal ((1+2*D/r)*(2*s)) := by
  apply lineLength8 hd hr hs bound
  intro x i y j _ l
  by_contra! k
  apply exit y j _ ⟨k,l⟩
  rw [sub_smul,show p+y • e-(y • e-x • e) = p+x • e by abel]
  exact mem x i
#print axioms lineLength8
#print axioms fixedLine8
