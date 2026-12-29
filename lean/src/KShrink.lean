import KSigma
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey

theorem sigmaSmall {u : Plane → Plane} {K S : Set Plane} {c side m : ℝ}
    (hm : 0 < m) (compact : ∀ γ ≤ m, IsCompact (sigmaGraph u K S c side γ))
    (ρ : Measure Plane) [IsFiniteMeasure ρ] :
    let σ := fun γ => Prod.fst '' sigmaGraph u K S c side γ
    Tendsto (fun n : ℕ => ρ (σ (min m (1/((n:ℝ)+1))) \ σ 0)) atTop (𝓝 0) := by
  intro σ
  let g := fun n : ℕ => min m (1/((n:ℝ)+1))
  let T := fun n => sigmaGraph u K S c side (g n)
  have k (n) : IsCompact (T n) := compact _ (min_le_left _ _)
  have h : Antitone T := by
    intro i j l z v
    have t : g j ≤ g i := by unfold g;gcongr
    exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.trans t⟩
  let B := fun n => σ (g n) \ σ 0
  have mono : Antitone B := fun _ _ l => sdiff_subset_sdiff (image_mono (h l)) Subset.rfl
  have mb (n) : MeasurableSet (B n) :=
    (k n).image continuous_fst |>.measurableSet.diff ((compact _ hm.le).image continuous_fst).measurableSet
  have e : (⋂ n, B n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x mx
    let F := fun n => T n ∩ {z : Plane × Plane | z.1 = x}
    have cf (n) : IsCompact (F n) := (k n).inter_right (isClosed_eq continuous_fst continuous_const)
    have nf (n) : (F n).Nonempty := by
      obtain ⟨z,a,b⟩ := (mem_iInter.mp mx n).1
      exact ⟨z,a,b⟩
    obtain ⟨z,l⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun n _ m => ⟨h (Nat.le_succ n) m.1,m.2⟩) nf (cf 0) (fun n => (cf n).isClosed)
    have j := (mem_iInter.mp l 0).1
    have b : tilt u c z.1 z.2 ≤ 0 := by
      by_contra! p
      obtain ⟨n,d⟩ := exists_nat_one_div_lt p
      exact (not_lt.mpr ((mem_iInter.mp l n).1.2.2.2.2.2.trans (min_le_right _ _))) d
    exact (mem_iInter.mp mx 0).2 ⟨z,⟨j.1,j.2.1,j.2.2.1,j.2.2.2.1,j.2.2.2.2.1,b⟩,(mem_iInter.mp l 0).2⟩
  have a := tendsto_measure_iInter_atTop (μ := ρ) (fun n => (mb n).nullMeasurableSet)
    mono ⟨0,measure_ne_top _ _⟩
  rw [e,measure_empty] at a
  exact a
#print axioms sigmaSmall
