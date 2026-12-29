import E1Open
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def projection8 (e : Plane) (o : Bool) (p s : Plane) :=
  p = s + (if o then dist p s else -dist p s) • e

def candidates8 (u : Plane → Plane) (K : Set Plane) (c ε β γ C₀ Λ η : ℝ)
    (i j : ℕ) (e : Plane) (o : Bool) : Set Triple8 :=
  {z | (z.1 ∈ pairs8 u c ε β K ∧ z.2 ∈ band8 u c ∧
        projection8 e o z.1.1 z.2 ∧ dist z.1.1 z.2 ≤ Real.sqrt (dy8 i) ∧
        z.1.1 ∉ thin8 u c ε C₀ ∧ gap8 u c z.1.1 ∈ bin8 j ∧
        z.1.1 ∈ above8 u c (Λ*Real.sqrt (dy8 i))) ∧
        tilt u c z.1.1 z.1.2 ≤ dy8 i ∧ dy8 (i+1) < tilt u c z.1.1 z.1.2 ∧
        tilt u c z.1.1 z.1.2 < γ ∧
        dist e (rayDir z.1.1 z.1.2) ≤ η*Real.sqrt (dy8 i)}

set_option maxHeartbeats 1800000 in
theorem candidatesSigma8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {K : Set Plane} (k : IsClosed K) {c ε : ℝ} (ec : ε < c)
    (co : ContinuousOn (alpha8 u) (band8 u c))
    (β γ C₀ Λ η : ℝ) (i j : ℕ) (e : Plane) (o : Bool) :
    IsSigmaCompact (candidates8 u K c ε β γ C₀ Λ η i j e o) := by
  have h := hs.continuous
  have f : Continuous (fun p => X (jacobian u p)) := Xc.comp (jacSmooth (hs.of_le (by simp)))
  have g : Continuous (gap8 u c) := continuous_const.sub f
  have l : IsClosed (band8 u c) := isClosed_closedBall.inter (isClosed_eq f continuous_const)
  let W := {z : Triple8 | z.1 ∈ pairs8 u c ε β K ∧ z.2 ∈ band8 u c ∧
        projection8 e o z.1.1 z.2 ∧ dist z.1.1 z.2 ≤ Real.sqrt (dy8 i) ∧
        z.1.1 ∉ thin8 u c ε C₀ ∧ gap8 u c z.1.1 ∈ bin8 j ∧
        z.1.1 ∈ above8 u c (Λ*Real.sqrt (dy8 i))}
  let F := {z : Triple8 | (z.1.1 ∈ K ∧ z.1.1 ∈ cell) ∧ z.1.2 ∈ K ∧
    z.2 ∈ band8 u c ∧ projection8 e o z.1.1 z.2 ∧ dist z.1.1 z.2 ≤ Real.sqrt (dy8 i) ∧
    gap8 u c z.1.1 ≤ dy8 j}
  let O := {z : Triple8 | c-β < X (jacobian u z.1.1) ∧ slack u c z.1.1 z.1.2 < ε*dist z.1.1 z.1.2 ∧
    C₀*Real.sqrt ε < gap8 u c z.1.1 ∧ dy8 (j+1) < gap8 u c z.1.1 ∧
    z.1.1 ∈ above8 u c (Λ*Real.sqrt (dy8 i))}
  have P : IsClosed {z : Triple8 | projection8 e o z.1.1 z.2} := by
    unfold projection8
    cases o <;> apply isClosed_eq <;> first | fun_prop | (simp;fun_prop)
  have cl : IsClosed F :=
    ((k.inter compactCell.isClosed).preimage continuous_fst.fst).inter
      ((k.preimage continuous_fst.snd).inter ((l.preimage continuous_snd).inter
      (P.inter ((isClosed_le (show Continuous (fun z : Triple8 => dist z.1.1 z.2) by fun_prop) (continuous_const (y := Real.sqrt (dy8 i)))).inter
        (isClosed_le (g.comp continuous_fst.fst) (continuous_const (y := dy8 j)))))))
  have op : IsOpen O :=
    (isOpen_lt continuous_const (f.comp continuous_fst.fst)).inter
      ((isOpen_lt (show Continuous (fun z : Triple8 => slack u c z.1.1 z.1.2) by unfold slack;fun_prop) (show Continuous (fun z : Triple8 => ε*dist z.1.1 z.1.2) by fun_prop)).inter
      ((isOpen_lt continuous_const (g.comp continuous_fst.fst)).inter
      ((isOpen_lt continuous_const (g.comp continuous_fst.fst)).inter
      ((aboveOpen8 hs co _).preimage continuous_fst.fst))))
  have eq : W = F ∩ O := by
    ext z
    simp only [W,F,O,mem_ofPred_eq,mem_inter_iff,pairs8,drop8,Set.mem_sdiff,released,trimK,
      thin8,farZone,bin8,mem_Ioc,not_le]
    constructor
    · tauto
    · intro a
      have n : ¬ (z.1.1 ∈ K ∧ ∀ q ∈ K, dist (u z.1.1) (u q) ≤ (c-ε)*dist z.1.1 q) := by
        intro w
        have b := a.2.2.1
        unfold slack at b
        linarith [w.2 _ a.1.2.1]
      tauto
  have w : IsSigmaCompact W := eq.symm ▸ sigmaOpen8 (isSigmaCompact_univ.of_isClosed_subset cl (subset_univ _)) op
  have v : ContinuousOn (fun z : Triple8 => tilt u c z.1.1 z.1.2) W := by
    intro z a
    obtain ⟨n,b⟩ := pair8Nonzero ec a.1
    have n₁ := (dist_pos.mpr n).ne'
    have n₂ := (dist_pos.mpr b).ne'
    have j := hs.continuous_fderiv (by simp)
    apply ContinuousAt.continuousWithinAt
    unfold tilt rayDir
    fun_prop
  have y : ContinuousOn (fun z : Triple8 => dist e (rayDir z.1.1 z.1.2)) W := by
    intro z a
    have n := (dist_pos.mpr (pair8Nonzero ec a.1).1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold rayDir
    fun_prop
  have u₁ := sigmaLE8 w v (continuousOn_const (c := dy8 i))
  have u₂ := sigmaLT8 u₁ (continuousOn_const (c := dy8 (i+1))) (v.mono fun _ h => h.1)
  have u₃ := sigmaLT8 u₂ (v.mono fun _ h => h.1.1) (continuousOn_const (c := γ))
  have u₄ := sigmaLE8 u₃ (y.mono fun _ h => h.1.1.1) (continuousOn_const (c := η*Real.sqrt (dy8 i)))
  convert u₄ using 1
  ext z
  simp only [candidates8,W,mem_ofPred_eq,and_assoc]
#print axioms candidatesSigma8
