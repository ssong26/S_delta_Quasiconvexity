import A2
open MeasureTheory Filter Topology
noncomputable section
namespace Morrey
def E1 (A : Mat) := E (X A) (Y A)
def Gd (d : ℝ) (A : Mat) := G d (X A) (Y A)
def ellD (d : ℝ) (A : Mat) := ell d (X A) (Y A)
def turn (u v : ℝ) : Mat := !![u,-v;v,u]
def Rotation (T : Mat) : Prop := ∃ u v : ℝ, u^2+v^2=1 ∧ T = turn u v
def rightJ (d : ℝ) (A : Mat) : Mat := d⁻¹ • (A * D 1 (-1))
def U (d : ℝ) (A : Mat) := d^2 * L (rightJ d A)
def leftJ (d : ℝ) (A : Mat) : Mat :=
  !![d⁻¹*A 0 0,d⁻¹*A 0 1;-(d⁻¹*A 1 0),-(d⁻¹*A 1 1)]
theorem nn (A : Mat) : 0 ≤ P A ∧ 0 ≤ R A := by unfold P R;constructor <;> positivity
theorem Eeq (A : Mat) : E1 A = L A - A.det := by
  unfold E1 E L
  split
  · simp
  · rw [detPR];unfold X Y;ring
theorem swaps {d : ℝ} (hd : 0 < d) (A : Mat) :
    P (rightJ d A) = R A / d ∧ R (rightJ d A) = P A / d ∧
    P (leftJ d A) = R A / d ∧ R (leftJ d A) = P A / d := by
  have aux (z : ℝ) (hz : 0 ≤ z) (v : ℝ) (hv : 0 ≤ v)
      (h : (2*z)^2 = (2*v)^2/d^2) : z = v/d := by
    have : z^2 = (v/d)^2 := by rw [div_pow];field_simp at h ⊢;linarith
    nlinarith [div_nonneg hv hd.le]
  have e : rightJ d A = !![d⁻¹*A 0 0,-(d⁻¹*A 0 1);d⁻¹*A 1 0,-(d⁻¹*A 1 1)] := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [rightJ,D,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨aux _ (nn _).1 _ (nn _).2 ?_,aux _ (nn _).2 _ (nn _).1 ?_,
    aux _ (nn _).1 _ (nn _).2 ?_,aux _ (nn _).2 _ (nn _).1 ?_⟩
  all_goals
    simp only [(squares _).1,(squares _).2,e,leftJ]
    simp
    field_simp
    ring
theorem Uform {d : ℝ} (hd : 0 < d) (A : Mat) :
    U d A = if X A ≤ d then R A ^2 - P A ^2 else 2*d*R A-d^2 := by
  obtain ⟨a,b,_,_⟩ := swaps hd A
  have e : X (rightJ d A) ≤ 1 ↔ X A ≤ d := by
    rw [X,a,b,← add_div,div_le_iff₀ hd,X,one_mul,add_comm]
  unfold U L
  simp only [e,detPR,a,b]
  split <;> field_simp
theorem Uleft {d : ℝ} (hd : 0 < d) (A : Mat) : U d A = d^2 * L (leftJ d A) := by
  obtain ⟨a,b,c,e⟩ := swaps hd A
  unfold U L X
  rw [detPR,detPR,a,b,c,e]
theorem turnR (A : Mat) (u v : ℝ) : R (A-turn u v) = R A := by
  unfold R
  simp [turn]

theorem planeP (A : Mat) : ‖pair ((A 0 0+A 1 1)/2) ((A 1 0-A 0 1)/2)‖ = P A := by
  let z := pair ((A 0 0+A 1 1)/2) ((A 1 0-A 0 1)/2)
  have h := nsq z
  change ‖z‖^2 = ((A 0 0+A 1 1)/2)^2+((A 1 0-A 0 1)/2)^2 at h
  change ‖z‖ = P A
  nlinarith [(squares A).1,norm_nonneg z,(nn A).1]
def conformal (A : Mat) := pair ((A 0 0+A 1 1)/2) ((A 1 0-A 0 1)/2)
theorem pShift (A : Mat) (u v : ℝ) :
    P (A-turn u v) = ‖conformal A - pair u v‖ := by
  have eq : conformal (A-turn u v) = conformal A - pair u v := by
    ext i;fin_cases i <;> simp [conformal,pair,turn] <;> ring
  rw [← eq];exact (planeP _).symm


theorem nearest (A : Mat) : ∃ u v : ℝ, u^2+v^2=1 ∧ P (A-turn u v) = |P A-1| := by
  let z := conformal A
  have h : ‖z‖ = P A := planeP A
  by_cases e : P A = 0
  · have ez : conformal A = 0 := norm_eq_zero.mp (h.trans e)
    refine ⟨1,0,by norm_num,?_⟩
    rw [pShift,ez,zero_sub,norm_neg,e]
    have b := nsq (pair 1 0)
    change ‖pair 1 0‖^2 = (1:ℝ)^2+0^2 at b
    norm_num; nlinarith [norm_nonneg (pair 1 0)]
  have hp := lt_of_le_of_ne (nn A).1 (Ne.symm e)
  let w := (P A)⁻¹ • z
  have hw : ‖w‖ = 1 := by
    unfold w; rw [norm_smul,h,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ e]
  refine ⟨w 0,w 1,by rw [← nsq,hw];norm_num,?_⟩
  have ew : pair (w 0) (w 1) = w := by ext i;fin_cases i <;> rfl
  have eq : conformal A - w = (P A-1) • w := by
    rw [sub_smul,one_smul]
    congr 1
    exact (smul_inv_smul₀ e z).symm
  rw [pShift,ew,eq,norm_smul,hw,mul_one,Real.norm_eq_abs]
def profile (d r t : ℝ) := if t+r ≤ d then r^2-t^2 else 2*d*r-d^2
theorem profMono (d r a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    profile d r b ≤ profile d r a := by
  unfold profile
  split_ifs <;> nlinarith
theorem profG (d : ℝ) (A : Mat) :
    Gd d A = profile d (R A) |P A-1| := by
  unfold Gd G X Y profile ell
  have e : |P A-1|+R A ≤ d ↔ P A+R A-1 ≤ d ∧ 1-(P A-R A) ≤ d := by
    rw [← le_sub_iff_add_le,abs_le];constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  simp only [e,sq_abs]
  split <;> ring
theorem Uturn {d : ℝ} (hd : 0 < d) (A : Mat) (u v : ℝ) :
    U d (A-turn u v) = profile d (R A) (P (A-turn u v)) := by
  rw [Uform hd,X,turnR];rfl
theorem U_le_G {d : ℝ} (hd : 0 < d) (A T : Mat) (ht : Rotation T) :
    U d (A-T) ≤ Gd d A := by
  obtain ⟨u,v,h,rfl⟩ := ht
  rw [Uturn hd,profG]
  apply profMono _ _ _ _ (abs_nonneg _)
  have h1 : ‖pair u v‖ = 1 := by
    have b := nsq (pair u v)
    change ‖pair u v‖^2 = u^2+v^2 at b
    nlinarith [norm_nonneg (pair u v)]
  rw [pShift,← h1,← planeP A]
  exact abs_norm_sub_norm_le _ _
theorem G_touch {d : ℝ} (hd : 0 < d) (A : Mat) :
    ∃ T, Rotation T ∧ U d (A-T) = Gd d A := by
  obtain ⟨u,v,h,e⟩ := nearest A
  exact ⟨turn u v,⟨u,v,h,rfl⟩,by rw [Uturn hd,profG,e]⟩
#print axioms nn
#print axioms Eeq
#print axioms swaps
#print axioms Uform
#print axioms Uleft
#print axioms turnR
#print axioms planeP
#print axioms pShift
#print axioms nearest
#print axioms profMono
#print axioms profG
#print axioms Uturn
#print axioms U_le_G
#print axioms G_touch


