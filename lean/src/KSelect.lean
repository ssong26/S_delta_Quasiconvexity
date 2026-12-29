import KPatch
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey

def partnerSet (u : Plane → Plane) (K S : Set Plane) (c side γ : ℝ) :=
  Prod.fst '' sigmaGraph u K S c side γ
def innerLength (u : Plane → Plane) (K S : Set Plane) (c : ℝ) :=
  peak ((fun z : Plane × Plane => (z.1,dist z.1 z.2)) '' sigmaGraph u K S c (-1) 0)

theorem selectPZero {u : Plane → Plane} {K S : Set Plane} {c m : ℝ}
    (hm : 0 < m) (compact : ∀ side γ : ℝ, γ ≤ m → IsCompact (sigmaGraph u K S c side γ))
    (ρ : Measure Plane) [IsFiniteMeasure ρ] {ε : ENNReal} (he : 0 < ε)
    {upper : ℝ} (hu : 0 < upper) :
    let A := partnerSet u K S c (-1)
    let B := partnerSet u K S c 1
    let L := innerLength u K S c
    ∃ γ ∈ Ioo (0:ℝ) upper, γ ≤ m ∧ ∃ P₀ ⊆ A 0 \ B γ,
      IsCompact P₀ ∧ ContinuousOn L P₀ ∧ IsCompact (B 0) ∧
      ρ ((A γ ∪ B γ) \ (P₀ ∪ B 0)) ≤ ε+ε+ε ∧
      ∀ p ∈ P₀, (∃ q, (p,q) ∈ sigmaGraph u K S c (-1) 0 ∧ dist p q = L p) ∧
        ∀ q, (p,q) ∈ sigmaGraph u K S c (-1) 0 → dist p q ≤ L p := by
  intro A B L
  let g := fun n : ℕ => min m (1/((n:ℝ)+1))
  have a : ∀ᶠ n in atTop, ρ (A (g n) \ A 0) < ε :=
    (sigmaSmall hm (compact (-1)) ρ).eventually (gt_mem_nhds he)
  have b : ∀ᶠ n in atTop, ρ (B (g n) \ B 0) < ε :=
    (sigmaSmall hm (compact 1) ρ).eventually (gt_mem_nhds he)
  obtain ⟨i,l⟩ := exists_nat_one_div_lt hu
  obtain ⟨n,⟨x,y⟩,z⟩ := ((a.and b).and (eventually_ge_atTop i)).exists
  have j : 1/((n:ℝ)+1) ≤ 1/((i:ℝ)+1) := by gcongr
  have small : g n < upper := lt_of_le_of_lt ((min_le_right m _).trans j) l
  have gm : g n ≤ m := min_le_left _ _
  have kB : IsCompact (B (g n)) := (compact 1 _ gm).image continuous_fst
  obtain ⟨P,sub,k,cont,v,top⟩ := lengthLusin (ρ := ρ) (compact (-1) 0 hm.le) kB.measurableSet he.ne'
  refine ⟨g n,⟨by unfold g;positivity,small⟩,gm,P,sub,k,cont,
    (compact 1 _ hm.le).image continuous_fst,?_,top⟩
  have u1 : (A (g n) ∪ B (g n)) \ (P ∪ B 0) ⊆
      (A (g n) \ A 0) ∪ (B (g n) \ B 0) ∪ ((A 0 \ B (g n)) \ P) := by
    intro p h
    simp only [Set.mem_union,Set.mem_sdiff] at h ⊢
    tauto
  exact (measure_mono u1).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add x.le y.le)) v.le))
#print axioms selectPZero


