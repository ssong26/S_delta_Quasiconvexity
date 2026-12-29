import KSide
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

def levelNormal (f : Plane → ℝ) (s : Plane) := ‖grad f s‖⁻¹ • grad f s

theorem twoSideLevel {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {S : Set Plane} (k : IsCompact S) (gap : ∀ s ∈ S, |Y (jacobian u s)| < X (jacobian u s))
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    let f := fun x => X (jacobian u x)
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ s ∈ S, f s = c → m ≤ ‖fderiv ℝ f s‖ →
      ∀ p q x y : Plane, s ≠ q → u p ≠ u q →
      areaSign 0 (levelNormal f s) (x-s) ≤ 0 → 0 ≤ areaSign 0 (levelNormal f s) (y-s) →
      ∀ D A : ℝ, D < δ → (∀ z ∈ ({x,y} : Set Plane), f z = c ∧ dist z s ≤ D ∧ A ≤ slack u c z q) →
        A-(C+c/(2*dist s q))*D^2 ≤ supportH u c p q s := by
  intro f
  obtain ⟨d,a,B,b,h⟩ := quadraticError (f := f) k (fun s l => levelSmoothTwo hs (gap s l))
  obtain ⟨r,l,G,g,e⟩ := quadraticError (f := u) k (fun s _ =>
    (show ContDiff ℝ 2 u from hs.of_le (by simp)).contDiffAt)
  refine ⟨min d r,lt_min a l,2*c*(B/m)+G,by positivity,?_⟩
  intro s v lev reg p q x y n ne left right D A small w
  have gn : ‖grad f s‖ = ‖fderiv ℝ f s‖ := by simp [grad]
  have pos : 0 < ‖grad f s‖ := gn.symm ▸ hm.trans_le reg
  have hn : ‖levelNormal f s‖ = 1 := by
    rw [levelNormal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  apply twoSideBase hc n ne lev.le g.le (by positivity : 0 ≤ B/m) hn left right
  intro z mz
  obtain ⟨hz,t,zq⟩ := w z mz
  obtain ⟨td,tr⟩ := lt_min_iff.mp (t.trans_lt small)
  refine ⟨t,zq,?_,e s v z tr⟩
  have err := h s v z td
  rw [hz,lev,sub_self,zero_sub,norm_neg,Real.norm_eq_abs] at err
  rw [levelNormal,real_inner_smul_left,ev,der,abs_mul,abs_of_pos (inv_pos.mpr pos),
    ← div_eq_inv_mul,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) err hm (by rw [gn];exact reg)
#print axioms twoSideLevel

