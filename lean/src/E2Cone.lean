import E2Count
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem coneMember8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {p s e v w : Plane} {g c C M R : ℝ} (hg : 0 < g) (hM : 0 ≤ M)
    (lev : s ∈ band8 u c) (gap : g ≤ X (jacobian u s)-|Y (jacobian u s)|)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (sat : fderiv ℝ u p v = X (jacobian u p) • w)
    (close : dist e v ≤ (C+1)*R) (ds : dist p s ≤ R)
    (lip : dist (fderiv ℝ u s) (fderiv ℝ u p) ≤ M*dist s p) :
    s ∈ cone8 u c ((C+1+12/g*M)*R) e := by
  have xp : 0 < X (jacobian u s) := by linarith [abs_nonneg (Y (jacobian u s))]
  obtain ⟨τ,j⟩ := smoothTau hs (show |Y (jacobian u s)| < X (jacobian u s) by linarith)
  obtain ⟨_,a,b⟩ := j.self_of_nhds
  obtain ⟨t,ht,eq,sign⟩ : ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u s t‖ = X (jacobian u s) ∧
      0 ≤ ⟪t,v⟫ := by
    rcases le_total 0 ⟪τ s,v⟫ with l|l
    · exact ⟨_,a,b,l⟩
    · exact ⟨-τ s,by simp [a],by simp [b],by rw [inner_neg_left];exact neg_nonneg.mpr l⟩
  let z := (X (jacobian u s))⁻¹ • fderiv ℝ u s t
  have hz : ‖z‖ = 1 := by
    unfold z;rw [norm_smul,eq,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp),inv_mul_cancel₀ xp.ne']
  have top : fderiv ℝ u s t = X (jacobian u s) • z := (smul_inv_smul₀ xp.ne' _).symm
  have d := stableTop8 hg gap ht hz hv hw top sat sign
  rw [dist_comm s p] at lip
  have l := d.trans (mul_le_mul_of_nonneg_left
    (lip.trans (mul_le_mul_of_nonneg_left ds hM)) (by positivity))
  exact ⟨lev,t,ht,eq.trans lev.2,by linarith [dist_triangle_right e t v]⟩

theorem normalOn8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) {c : ℝ}
    (N1 : ∀ p, X (jacobian u p) = c → |Y (jacobian u p)| < c)
    (N2 : ∀ p, X (jacobian u p) = c → 0 < ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) :
    ContinuousOn (levelNormal (fun x => X (jacobian u x))) (band8 u c) := by
  intro p j
  let f := fun x => X (jacobian u x)
  have sm : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    (levelSmoothTwo hs ((N1 _ j.2).trans_eq (Eq.symm j.2))).fderiv_right (by norm_num)
  have gr : ContinuousAt (grad f) p :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.continuousAt.comp sm.continuousAt
  have a : 0 < ‖grad f p‖ := by simpa [grad,f] using N2 _ j.2
  exact ((gr.norm.inv₀ a.ne').smul gr).continuousWithinAt
#print axioms coneMember8
#print axioms normalOn8
