import TCount
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem chartMax {D : Type} [TopologicalSpace D] {W : Set D} (h : IsCompact W)
    {w f : D → ℝ} (hw : Continuous w) (hf : Continuous f) :
    ∃ a : ℝ → ℝ, Measurable a ∧ (∀ z ∈ W, f z ≤ a (w z)) ∧
      (∀ t ∈ w '' W, ∃ z ∈ W, w z = t ∧ f z = a t) ∧
      (∀ r : ℝ, IsCompact {t ∈ w '' W | r ≤ a t}) := by
  classical
  have ex (t : ℝ) : ∃ b : ℝ, (t ∉ w '' W → b = 0) ∧
      (∀ z ∈ W, w z = t → f z ≤ b) ∧ (t ∈ w '' W → ∃ z ∈ W, w z = t ∧ f z = b) := by
    by_cases m : t ∈ w '' W
    · have k := h.inter_right (isClosed_eq hw (continuous_const (y := t)))
      obtain ⟨x,hx,l⟩ := k.exists_isMaxOn (by obtain ⟨x,m,e⟩ := m;exact ⟨x,m,e⟩) hf.continuousOn
      exact ⟨f x,fun n => (n m).elim,fun y hy e => l ⟨hy,e⟩,fun _ => ⟨x,hx.1,hx.2,rfl⟩⟩
    · exact ⟨0,fun _ => rfl,fun z hz e => (m ⟨z,hz,e⟩).elim,fun d => (m d).elim⟩
  choose a ha using ex
  have level (r : ℝ) : IsCompact {t ∈ w '' W | r ≤ a t} := by
    have e : {t ∈ w '' W | r ≤ a t} = w '' (W ∩ {z | r ≤ f z}) := by
      ext t
      constructor
      · rintro ⟨m,l⟩
        obtain ⟨z,hz,g,b⟩ := (ha t).2.2 m
        exact ⟨z,⟨hz,l.trans_eq b.symm⟩,g⟩
      · rintro ⟨z,⟨hz,l⟩,rfl⟩
        exact ⟨mem_image_of_mem _ hz,l.trans ((ha _).2.1 z hz rfl)⟩
    rw [e]
    exact (h.inter_right (isClosed_le continuous_const hf)).image hw
  refine ⟨a,measurable_of_Iio fun r => ?_,fun z m => (ha _).2.1 z m rfl,
    fun t m => (ha t).2.2 m,level⟩
  have e : a ⁻¹' Iio r = {t ∈ w '' W | r ≤ a t}ᶜ ∩ (w '' W ∪ {t : ℝ | 0 < r}) := by
    ext t
    by_cases m : t ∈ w '' W
    · change a t < r ↔ ¬ (t ∈ w '' W ∧ r ≤ a t) ∧ (t ∈ w '' W ∨ 0 < r)
      simp only [m,true_and,true_or,and_true,not_le]
    change a t < r ↔ ¬ (t ∈ w '' W ∧ r ≤ a t) ∧ (t ∈ w '' W ∨ 0 < r)
    simp only [m,false_and,not_false_eq_true,true_and,false_or,(ha t).1 m]
  rw [e]
  exact (level r).measurableSet.compl.inter
    ((h.image hw).measurableSet.union (by by_cases l : 0 < r <;> simp [l]))
#print axioms chartMax

