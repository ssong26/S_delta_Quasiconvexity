import LInverse
open Set Metric MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem localRayStrip {σ τ : ℝ → Plane} {w : ℝ}
    (cs : ContDiffAt ℝ 1 σ w) (ct : ContDiffAt ℝ 1 τ w)
    (ha : 0 < rayAlpha σ τ w) :
    ∃ δ > (0:ℝ), ∀ W ⊆ ball w δ,
      InjOn (rayMap σ τ) (capStrip W (fun _ => δ)) := by
  obtain ⟨F,eq,_,_,δ,hd,h⟩ := rayInverse cs ct ha
  refine ⟨δ,hd,?_⟩
  intro W sub
  rw [← eq]
  apply F.injOn.mono
  intro x m
  have a := (h (x 0) (x 1) (sub m.1) (by rw [abs_of_pos m.2.1];exact m.2.2)).1
  rwa [show pair (x 0) (x 1) = x by ext i;fin_cases i <;> rfl] at a

theorem capMeas {W : Set ℝ} {L ψ : ℝ → ℝ} (ms : MeasurableSet W)
    (l : Measurable L) (p : Measurable ψ) (η ξ ε : ℝ) :
    MeasurableSet (capStrip W (fun w => depthCap η ξ ε (L w) (ψ w))) := by
  have a : Measurable (fun x : Plane => x 0) := by fun_prop
  have b : Measurable (fun x : Plane => x 1) := by fun_prop
  have h : Measurable (fun w => depthCap η ξ ε (L w) (ψ w)) := by
    unfold depthCap;fun_prop
  exact (ms.preimage a).inter ((measurableSet_lt (measurable_const (a := (0:ℝ))) b).inter
    (measurableSet_le b (h.comp a)))
#print axioms localRayStrip
#print axioms capMeas

