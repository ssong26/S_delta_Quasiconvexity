import LArcUniform
open Set Metric MeasureTheory Filter Topology
noncomputable section
namespace Morrey
theorem arcBothSides {S : Set ℝ} (k : IsCompact S) {ν C : ℝ}
    (hn : 0 < ν) (hn' : ν ≤ 1) (hc : 0 < C)
    {ε : ENNReal} (he : 0 < ε) :
    ∃ P ⊆ S, IsCompact P ∧ volume (S \ P) < ε ∧
      ∃ δ > (0:ℝ), ∀ x ∈ P, ∀ d ∈ Ioo (0:ℝ) δ, ∀ y : ℝ, dist y x ≤ C*d →
        ∃ a ∈ S, ∃ b ∈ S, y-ν*d ≤ a ∧ a < y ∧ y < b ∧ b ≤ y+ν*d := by
  obtain ⟨P,s,m,j,r,hr,g⟩ := arcUniform k (show 0 < ν/(4*(C+1)) by positivity) he
  refine ⟨P,s,m,j,r/(C+1),by positivity,?_⟩
  intro x mx d hd y l
  have h := hd.1
  have v := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hd.2
  have p := mul_pos hn h
  have f (w : ℝ) (e : dist w y ≤ ν*d/2) : ∃ a ∈ S, |w-a| ≤ ν*d/4 := by
    have t : dist w x ≤ (C+1)*d := by nlinarith [dist_triangle w y x]
    obtain ⟨z,a,b⟩ := g x mx w (by linarith)
    refine ⟨z,a,?_⟩
    rw [← Real.dist_eq]
    refine b.trans ((mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ ν/(4*(C+1)))).trans_eq ?_)
    field_simp
  obtain ⟨a,ma,la⟩ := f (y-ν*d/2) (by rw [Real.dist_eq,abs_le];constructor <;> linarith)
  obtain ⟨b,mb,lb⟩ := f (y+ν*d/2) (by rw [Real.dist_eq,abs_le];constructor <;> linarith)
  rw [abs_le] at la lb
  exact ⟨a,ma,b,mb,by linarith,by linarith,by linarith,by linarith⟩
#print axioms arcBothSides
