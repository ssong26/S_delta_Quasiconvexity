import E1Filters
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def above8 (u : Plane → Plane) (c t : ℝ) :=
  {p : Plane | ∀ z ∈ band8 u c ∩ low8 (alpha8 u) t,
    infDist p {x | X (jacobian u x) = c} < dist p z}

theorem aboveOpen8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) {c : ℝ}
    (co : ContinuousOn (alpha8 u) (band8 u c)) (t : ℝ) :
    IsOpen (above8 u c t) := by
  have h : Continuous (fun p => X (jacobian u p)) := Xc.comp (jacSmooth (hs.of_le (by simp)))
  have k : IsCompact (band8 u c) := (isCompact_closedBall _ _).inter_right
    (isClosed_eq h continuous_const)
  have l : IsCompact (band8 u c ∩ low8 (alpha8 u) t) :=
    k.of_isClosed_subset (k.isClosed.isClosed_le co continuousOn_const) inter_subset_left
  apply isOpen_iff_mem_nhds.mpr
  intro p i
  let F := fun p => infDist p {x | X (jacobian u x) = c}
  have f : Continuous F := continuous_infDist_pt _
  change ∀ᶠ p in 𝓝 p, ∀ z ∈ band8 u c ∩ low8 (alpha8 u) t, F p < dist p z
  apply l.eventually_forall_of_forall_eventually
  intro z j
  exact (isOpen_lt (f.comp continuous_fst) (continuous_fst.dist continuous_snd)).eventually_mem
    (show F p < dist p z from i z j)

theorem aboveIff8 {u : Plane → Plane} {c t : ℝ} {p n : Plane}
    (nb : n ∈ band8 u c)
    (minim : ∀ z, X (jacobian u z) = c → dist p n ≤ dist p z)
    (uniq : ∀ z, X (jacobian u z) = c → dist p z ≤ dist p n → z = n) :
    p ∈ above8 u c t ↔ t < alpha8 u n := by
  let S := {x | X (jacobian u x) = c}
  have eq : infDist p S = dist p n := le_antisymm (infDist_le_dist_of_mem nb.2)
    ((le_infDist (show S.Nonempty from ⟨n,nb.2⟩)).mpr minim)
  constructor
  · intro h
    by_contra! v
    exact (h n ⟨nb,v⟩).ne eq
  · intro h z j
    change infDist p S < _
    rw [eq]
    by_contra! v
    exact (not_le.mpr h) (by rw [← uniq z j.1.2 v];exact j.2)
#print axioms aboveOpen8
#print axioms aboveIff8
