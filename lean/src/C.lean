import CEll
open MeasureTheory
noncomputable section
namespace Morrey

theorem G_quasiconvex (d : ℝ) (hd : 0 < d) (A : Mat) (φ : Plane → Plane)
    {K : NNReal} (hl : LipschitzWith K φ) (hp : Periodic2 φ) :
    Gd d A ≤ ∫ x, Gd d (A + jacobian φ x) ∂μ := by
  obtain ⟨T,ht,e⟩ := G_touch hd A
  rw [← e]
  refine (U_quasiconvex d hd (A-T) φ hl hp).trans
    (integral_mono (UI hd (A-T) hl) (GI d A hl) ?_)
  intro x
  dsimp only
  rw [sub_add_eq_add_sub]
  exact U_le_G hd _ T ht

theorem YleX (A : Mat) : Y A ≤ X A := by
  unfold X Y
  linarith [(nn A).2]

theorem S_of_X_ge_one (d : ℝ) (hd : 0 < d) (A : Mat) (φ : Plane → Plane)
    {K : NNReal} (hl : LipschitzWith K φ) (hp : Periodic2 φ) (hx : 1 ≤ X A) :
    S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  have eq : S d A = Gd d A := (lemma2 d _ _ hd (YleX A)).2.2.1 hx
  rw [eq]
  exact (G_quasiconvex d hd A φ hl hp).trans (integral_mono (GI d A hl) (SI d A hl)
    (fun x => (lemma2 d _ _ hd (YleX _)).2.2.2))

theorem S_of_ell_nonneg (d : ℝ) (hd : 0 < d) (A : Mat) (φ : Plane → Plane)
    {K : NNReal} (hl : LipschitzWith K φ) (hp : Periodic2 φ)
    (hx : X A ≤ 1) (he : 0 ≤ ellD d A) :
    S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  have eq : S d A = ellD d A := by
    rw [S,s,ite_eq_left hx]; exact max_eq_right he
  rw [eq]
  exact (ellQC d hd A φ hl hp).trans (integral_mono (jetI A hl (ellC d)) (SI d A hl)
    (fun x => (lemma2 d _ _ hd (YleX _)).1))

theorem S_reduction (d : ℝ) (hd : 0 < d)
    (remaining : ∀ (A : Mat) (φ : Plane → Plane) {K : NNReal},
      LipschitzWith K φ → Periodic2 φ → X A ≤ 1 → ellD d A < 0 →
      0 ≤ ∫ x, S d (A + jacobian φ x) ∂μ) :
    ∀ (A : Mat) (φ : Plane → Plane) {K : NNReal},
      LipschitzWith K φ → Periodic2 φ →
      S d A ≤ ∫ x, S d (A + jacobian φ x) ∂μ := by
  intro A φ K hl hp
  rcases le_total 1 (X A) with h|h
  · exact S_of_X_ge_one d hd A φ hl hp h
  rcases lt_or_ge (ellD d A) 0 with e|e
  · have eq : S d A = 0 := by rw [S,s,ite_eq_left h]; exact max_eq_left e.le
    rw [eq]
    exact remaining A φ hl hp h e
  · exact S_of_ell_nonneg d hd A φ hl hp h e
#print axioms G_quasiconvex
#print axioms YleX
#print axioms S_of_X_ge_one
#print axioms S_of_ell_nonneg
#print axioms S_reduction

