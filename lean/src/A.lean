import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.Function
noncomputable section
namespace Morrey
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def P (A : Mat) := Real.sqrt ((A 0 0 + A 1 1)^2 + (A 1 0 - A 0 1)^2) / 2
def R (A : Mat) := Real.sqrt ((A 0 0 - A 1 1)^2 + (A 1 0 + A 0 1)^2) / 2
def X (A : Mat) := P A + R A
def Y (A : Mat) := P A - R A
def ell (d x y : ℝ) := d*(x-y-d)
def s (d x y : ℝ) := if x ≤ 1 then max 0 (ell d x y) else
  if x-1 ≤ d ∧ 1-y ≤ d then (x-1)*(1-y) else ell d x y
def S (d : ℝ) (A : Mat) := s d (X A) (Y A)
def E (x y : ℝ) := if x ≤ 1 then 0 else (x-1)*(1-y)
def G (d x y : ℝ) := if x-1 ≤ d ∧ 1-y ≤ d then (x-1)*(1-y) else ell d x y
def cost (c x y : ℝ) := (x-c)*(y+c)
theorem id2 (d x y : ℝ) : (x-1)*(1-y)-ell d x y = (x-1-d)*(1-y-d) := by unfold ell; ring
theorem lemma2 (d x y : ℝ) (hd : 0 < d) (hy : y ≤ x) :
    ell d x y ≤ s d x y ∧ (x ≤ 1+d → E x y ≤ s d x y) ∧
    (1 ≤ x → s d x y = G d x y) ∧ G d x y ≤ s d x y := by
  have h := id2 d x y
  have a := le_max_left (0:ℝ) (ell d x y)
  have b := le_max_right (0:ℝ) (ell d x y)
  by_cases hx : x ≤ 1
  · simp only [s,E,ite_eq_left hx,G]
    split
    · refine ⟨b,fun _ => a,fun he => ?_, le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) a⟩
      rw [max_eq_left (by nlinarith : ell d x y ≤ 0)]
      nlinarith
    · exact ⟨b,fun _ => a,fun he => max_eq_right (mul_nonneg hd.le (by grind)),b⟩
  · simp only [s,E,ite_eq_right hx,G]
    split
    · rename_i hq
      exact ⟨by nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq.1) (sub_nonpos.mpr hq.2)],fun _ => le_rfl,fun _ => trivial,le_rfl⟩
    · refine ⟨le_rfl,fun hc => ?_,fun _ => trivial,le_rfl⟩
      have hq : d < 1-y := by grind
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x-1-d ≤ 0 by linarith) (show 0 ≤ 1-y-d by linarith)]
theorem lemma3 (d x y : ℝ) (hd : 0 < d) (hx : 0 ≤ x) (hy : y ≤ x) :
    let c := 1+d
    ell d x y = d-d/c*(x*y)+d/c*cost c x y ∧
    (x ≤ c → E x y ≤ d-d/c*(x*y)) ∧ (x = c → E x y = d-d/c*(x*y)) := by
  dsimp only
  have hc : 0 < 1+d := by linarith
  refine ⟨by unfold ell cost; field_simp; ring, fun h => ?_, fun h => ?_⟩
  · unfold E
    split
    · field_simp
      nlinarith [mul_nonneg hd.le (show 0 ≤ 1+d-x*y by nlinarith)]
    · field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+d-y by linarith)]
  · subst x
    rw [E, ite_eq_right (by linarith : ¬ 1+d ≤ 1)]
    field_simp
    ring
theorem squares (A : Mat) :
    (2*P A)^2 = (A 0 0+A 1 1)^2+(A 1 0-A 0 1)^2 ∧
    (2*R A)^2 = (A 0 0-A 1 1)^2+(A 1 0+A 0 1)^2 := by
  unfold P R
  constructor <;> rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.sq_sqrt (by positivity)]
theorem detPR (A : Mat) : A.det = P A ^ 2 - R A ^ 2 := by
  rw [Matrix.det_fin_two]
  nlinarith only [(squares A).1,(squares A).2]
theorem point (c k u v a y : ℝ) (hc : 0 ≤ c) :
    let F : Mat := (!![c-k*u,-k*v; -a*u,y-a*v]);
    -cost c (X F) (Y F) ≤ k*u*(y+c) := by
  intro F
  have hr : 0 ≤ R F := by unfold R; positivity
  have hh : F 0 0-F 1 1 ≤ 2*R F := by nlinarith [(squares F).2,sq_nonneg (F 1 0+F 0 1)]
  have h := mul_le_mul_of_nonneg_left hh hc
  have e := detPR F
  rw [Matrix.det_fin_two] at e
  unfold cost X Y
  change c*((c-k*u)-(y-a*v)) ≤ c*(2*R F) at h
  change (c-k*u)*(y-a*v)-(-k*v)*(-a*u) = P F ^ 2 - R F ^ 2 at e
  nlinarith only [h,e]
def L (A : Mat) := if X A ≤ 1 then A.det else 2*P A-1
def g (A : Mat) (z w : ℝ) := z*A 1 1-w*A 1 0+z*(A 0 0-z)+w*(A 0 1-w)
theorem A1 (A : Mat) :
    2*P A-1 ≤ L A ∧ (∀ z w : ℝ, z^2+w^2=1 → g A z w ≤ L A) ∧
    ((A 0 0)^2+(A 0 1)^2 ≤ 1 → g A (A 0 0) (A 0 1) = A.det ∧ A.det ≤ L A) := by
  have hp : 0 ≤ P A := by unfold P; positivity
  have hr : 0 ≤ R A := by unfold R; positivity
  have h : 2*P A-1 ≤ L A := by
    unfold L X
    split
    · rw [detPR]; nlinarith
    · exact le_rfl
  refine ⟨h, fun z w hz => le_trans ?_ h, fun ha => ⟨by unfold g; rw [Matrix.det_fin_two]; ring, ?_⟩⟩
  · have b := (squares A).1
    have hsq : (z*(A 0 0+A 1 1)-w*(A 1 0-A 0 1))^2 ≤ (2*P A)^2 := by
      rw [b]
      nlinarith only [congrArg (fun t : ℝ => t*((A 0 0+A 1 1)^2+(A 1 0-A 0 1)^2)) hz,
        sq_nonneg (z*(A 1 0-A 0 1)+w*(A 0 0+A 1 1))]
    unfold g
    nlinarith
  · have hy : P A ≤ 1+R A := by
      have hdot : (-A 0 0*(A 0 0-A 1 1)-A 0 1*(A 1 0+A 0 1))^2 ≤ (2*R A)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ (A 0 0-A 1 1)^2+(A 1 0+A 0 1)^2 by positivity),
          (squares A).2,sq_nonneg (A 0 0*(A 1 0+A 0 1)-A 0 1*(A 0 0-A 1 1))]
      have hh : -A 0 0*(A 0 0-A 1 1)-A 0 1*(A 1 0+A 0 1) ≤ 2*R A := by nlinarith
      nlinarith [(squares A).1,(squares A).2]
    unfold L X
    split
    · exact le_rfl
    · rw [detPR]; nlinarith
def D (a b : ℝ) : Mat := !![a,0;0,b]
theorem diag (a b : ℝ) : P (D a b) = |a+b|/2 ∧ R (D a b) = |a-b|/2 ∧ (D a b).det = a*b := by
  simp [P,R,D,Matrix.det_fin_two,Real.sqrt_sq_eq_abs]
theorem checks : S 1 0 = 0 ∧ S 1 (3 • (1 : Mat)) = -1 := by
  have e : (3 • (1 : Mat)) = D 3 3 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [D]
  rw [e]
  norm_num [S,s,X,Y,(diag 3 3).1,(diag 3 3).2,ell]
  norm_num [P,R]
theorem witness (d : ℝ) (hd : 0 < d) (hu : d ≤ 2) :
    let A := D (1+d) (1+d)
    let B := D 1 (1-d)
    let C := D (1-d) 1
    let M := D (1-d/3) (1-d/3)
    (1/9:ℝ) • A + (4/9:ℝ) • B + (4/9:ℝ) • C = M ∧
    A.det/9+4/9*B.det+4/9*C.det=M.det ∧
    (d < 1 → 0 < A.det ∧ 0 < B.det ∧ 0 < C.det ∧ 0 < M.det) ∧
    S d A = -d^2 ∧ S d B = 0 ∧ S d C = 0 ∧ S d M = 0 ∧
    S d A/9+4/9*S d B+4/9*S d C < S d M := by
  intro A B C M
  have ha : S d A = -d^2 := by
    unfold A S X Y
    rw [(diag _ _).1,(diag _ _).2.1, abs_of_pos (by linarith),sub_self,abs_zero]
    unfold s ell
    rw [ite_eq_right (by linarith), ite_eq_left (by constructor <;> linarith)]
    ring
  have aux (a b : ℝ) (h : a+b=2-d) (k : |a-b|=d) : S d (D a b) = 0 := by
    unfold S X Y
    rw [(diag _ _).1,(diag _ _).2.1,h,k,abs_of_nonneg (by linarith : 0 ≤ 2-d)]
    unfold s ell
    rw [ite_eq_left (by linarith),max_eq_left (by nlinarith)]
  have hb : S d B = 0 := aux _ _ (by ring) (by rw [abs_of_pos (by linarith)];ring)
  have hc : S d C = 0 := aux _ _ (by ring) (by rw [abs_of_neg (by linarith)];ring)
  have hm : S d M = 0 := by
    unfold M S X Y
    rw [(diag _ _).1,(diag _ _).2.1,abs_of_pos (by linarith),sub_self,abs_zero]
    unfold s ell
    rw [ite_eq_left (by linarith),max_eq_left (by nlinarith)]
  refine ⟨?_,?_,?_,ha,hb,hc,hm,by rw [ha,hb,hc,hm];nlinarith⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,C,M,D] <;> ring
  · simp only [A,B,C,M,(diag _ _).2.2]; ring
  · intro h
    simp only [A,B,C,M,(diag _ _).2.2]
    have : 0 < 1-d/3 := by linarith
    have : 0 < 1-d := by linarith
    repeat' apply And.intro
    all_goals positivity


def liftM (A : Mat) : Mat × ℝ := (A,A.det)
def PolyOn (f : Mat → ℝ) (U : Set Mat) : Prop :=
  ∃ (T : Set (Mat × ℝ)) (H : Mat × ℝ → ℝ), ConvexOn ℝ T H ∧
    ∀ A ∈ U, liftM A ∈ T ∧ H (liftM A) = f A
theorem nonpoly (d : ℝ) (hd : 0 < d) (hu : d ≤ 2) :
    ¬ PolyOn (S d) Set.univ ∧ (d < 1 → ¬ PolyOn (S d) {A | 0 < A.det}) := by
  let A := D (1+d) (1+d)
  let B := D 1 (1-d)
  let C := D (1-d) 1
  let M := D (1-d/3) (1-d/3)
  obtain ⟨hm,he,hp,_,_,_,_,hs⟩ := witness d hd hu
  suffices h : ∀ U : Set Mat, A ∈ U → B ∈ U → C ∈ U → M ∈ U → ¬ PolyOn (S d) U by
    exact ⟨h _ (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _),
      fun t => h _ (hp t).1 (hp t).2.1 (hp t).2.2.1 (hp t).2.2.2⟩
  rintro U ha hb hc hm' ⟨T,H,hH,h⟩
  obtain ⟨a,ea⟩ := h A ha
  obtain ⟨b,eb⟩ := h B hb
  obtain ⟨c,ec⟩ := h C hc
  have em := (h M hm').2
  have half : (1/2:ℝ) + 1/2 = 1 := by norm_num
  have t := hH.1 b c (by norm_num) (by norm_num) half
  have i := hH.2 b c (by norm_num) (by norm_num) half
  have j := hH.2 a t (by norm_num) (by norm_num) (show (1/9:ℝ)+8/9=1 by norm_num)
  have eq : (1/9:ℝ) • liftM A + (8/9:ℝ) • ((1/2:ℝ) • liftM B + (1/2:ℝ) • liftM C) = liftM M := by
    rw [smul_add,smul_smul,smul_smul,show (8/9:ℝ)*(1/2)=4/9 by norm_num,← add_assoc]
    apply Prod.ext
    · exact hm
    · change (1/9:ℝ)*A.det+4/9*B.det+4/9*C.det=M.det
      rw [← show A.det/9=(1/9:ℝ)*A.det by ring]
      exact he
  rw [eq,em,ea] at j
  rw [eb,ec] at i
  simp only [smul_eq_mul] at i j
  change S d A/9+4/9*S d B+4/9*S d C < S d M at hs
  linarith only [i,j,hs]
#print axioms id2
#print axioms lemma2
#print axioms lemma3
#print axioms squares
#print axioms detPR
#print axioms point
#print axioms A1
#print axioms diag
#print axioms checks
#print axioms witness
#print axioms nonpoly
