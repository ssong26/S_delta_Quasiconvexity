import TOuter
import TMaximal
import Mathlib.Topology.Semicontinuity.Basic
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey
variable {E : Type} [TopologicalSpace E] [T2Space E]

def peak (G : Set (E × ℝ)) (x : E) : ℝ := sSup {r | (x,r) ∈ G}

theorem peakAt {G : Set (E × ℝ)} (k : IsCompact G) {x : E} (h : x ∈ Prod.fst '' G) :
    (x,peak G x) ∈ G ∧ ∀ r, (x,r) ∈ G → r ≤ peak G x := by
  obtain ⟨⟨x,v⟩,hv,rfl⟩ := h
  obtain ⟨⟨a,b⟩,⟨m,e⟩,maxb⟩ := (k.inter_right (isClosed_eq continuous_fst
    (continuous_const (y := x)))).exists_isMaxOn ⟨(x,v),hv,rfl⟩ continuous_snd.continuousOn
  change a = x at e
  subst a
  have l : IsGreatest {r | (x,r) ∈ G} b := ⟨m,fun r hr => maxb (a := (x,r)) ⟨hr,rfl⟩⟩
  rw [peak,l.csSup_eq]
  exact ⟨m,fun _ h => l.2 h⟩

omit [TopologicalSpace E] [T2Space E] in
theorem peakEmpty {G : Set (E × ℝ)} {x : E} (h : x ∉ Prod.fst '' G) : peak G x = 0 := by
  have a : {r | (x,r) ∈ G} = ∅ := eq_empty_of_forall_notMem fun r hr => h ⟨(x,r),hr,rfl⟩
  rw [peak,a,Real.sSup_empty]

theorem peakUSC {G : Set (E × ℝ)} (k : IsCompact G) (nn : ∀ z ∈ G, 0 ≤ z.2) :
    UpperSemicontinuous (peak G) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases l : y ≤ 0
  · have eq : peak G ⁻¹' Ici y = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases h : x ∈ Prod.fst '' G
      · exact l.trans (nn _ (peakAt k h).1)
      · exact show y ≤ peak G x by rw [peakEmpty h];exact l
    rw [eq];exact isClosed_univ
  have eq : peak G ⁻¹' Ici y = Prod.fst '' (G ∩ Prod.snd ⁻¹' Ici y) := by
    ext x
    constructor
    · intro a
      by_cases h : x ∈ Prod.fst '' G
      · exact ⟨(x,_),⟨(peakAt k h).1,a⟩,rfl⟩
      · exact (l ((show y ≤ peak G x from a).trans_eq (peakEmpty h))).elim
    · rintro ⟨⟨x,r⟩,⟨m,b⟩,rfl⟩
      exact (show y ≤ r from b).trans ((peakAt k ⟨(x,r),m,rfl⟩).2 r m)
  rw [eq]
  exact ((k.inter_right (isClosed_Ici.preimage continuous_snd)).image continuous_fst).isClosed

#print axioms peakAt
#print axioms peakEmpty
#print axioms peakUSC

