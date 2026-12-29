import TChart
open Set MeasureTheory Metric
noncomputable section
namespace Morrey

theorem parallelSlope {S : Set ℝ} {a : ℝ} (ha : 0 < a) (s : ℝ → ℝ)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ r : ℝ, |r| < a →
      x+r*s x ≠ y+r*s y) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    |s x-s y| ≤ |x-y|/a := by
  by_contra! h
  have p : 0 < |s x-s y| := lt_of_le_of_lt (div_nonneg (abs_nonneg _) ha.le) h
  have ne := abs_pos.mp p
  have n : x ≠ y := by rintro rfl; exact ne (sub_self _)
  have lt : |(y-x)/(s x-s y)| < a := by
    rw [abs_div,abs_sub_comm y,div_lt_iff₀ p]
    linarith [(div_lt_iff₀ ha).mp h]
  apply sep x hx y hy n _ lt
  field_simp
  ring

theorem transverseDirection {S : Set ℝ} {a : ℝ} (ha : 0 < a)
    (s b : ℝ → ℝ) (τ : ℝ → Plane) (e f : Plane) (he : ‖e‖ = 1)
    (chart : ∀ x ∈ S, ‖τ x‖ = 1 ∧ 1 ≤ b x ∧ b x • τ x = s x • e + f)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ r : ℝ, |r| < a →
      x+r*s x ≠ y+r*s y) :
    LipschitzOnWith (2/a).toNNReal τ S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨u,l,q⟩ := chart x hx
  obtain ⟨v,k,p⟩ := chart y hy
  have eq : ‖b x • τ x-b y • τ y‖ = |s x-s y| := by
    rw [q,p,add_sub_add_right_eq_sub,← sub_smul,norm_smul,he,Real.norm_eq_abs,mul_one]
  have d := abs_norm_sub_norm_le (b x • τ x) (b y • τ y)
  rw [eq,norm_smul,norm_smul,u,v,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < b x),abs_of_pos (by linarith : 0 < b y)] at d
  have t := norm_sub_le (b x • τ x-b y • τ y) ((b x-b y) • τ y)
  rw [eq,norm_smul,v,mul_one,Real.norm_eq_abs,show b x • τ x-b y • τ y-(b x-b y) • τ y =
    b x • (τ x-τ y) by rw [smul_sub,sub_smul];abel,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < b x)] at t
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,dist_eq_norm,div_mul_eq_mul_div]
  linarith [parallelSlope ha s sep hx hy,
    mul_le_mul_of_nonneg_right l (norm_nonneg (τ x-τ y)),
    show 2*|x-y|/a = 2*(|x-y|/a) by ring]

theorem imageDirection {S : Set ℝ} {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {v : Plane → Plane} (hv : LipschitzWith c.toNNReal v)
    {ℓ τ t : ℝ → Plane} {k : NNReal} (hl : LipschitzOnWith 1 ℓ S)
    (ht : LipschitzOnWith k τ S)
    (eq : ∀ x ∈ S, v (ℓ x+r • τ x) = v (ℓ x)+(c*r) • t x) :
    LipschitzOnWith (2/r+(k:ℝ)).toNNReal t S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have b := hv.dist_le_mul (ℓ x+r • τ x) (ℓ y+r • τ y)
  rw [eq x hx,eq y hy,Real.coe_toNNReal _ hc.le] at b
  have z := hv.dist_le_mul (ℓ x) (ℓ y)
  rw [Real.coe_toNNReal _ hc.le] at z
  have a := hl.dist_le_mul x hx y hy
  rw [NNReal.coe_one,one_mul] at a
  have j := dist_add_add_le (ℓ x) (r • τ x) (ℓ y) (r • τ y)
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr] at j
  have l := dist_triangle (v (ℓ x)+(c*r) • t x) (v (ℓ y)+(c*r) • t y)
    (v (ℓ x)+(c*r) • t y)
  rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos (mul_pos hc hr),
    dist_add_right,dist_comm (v (ℓ y)) (v (ℓ x))] at l
  rw [Real.coe_toNNReal _ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos hc hr)
  rw [show c*r*((2/r+(k:ℝ))*dist x y) = 2*c*dist x y+c*r*((k:ℝ)*dist x y) by field_simp]
  linarith [mul_le_mul_of_nonneg_left j hc.le,mul_le_mul_of_nonneg_left a hc.le,
    mul_le_mul_of_nonneg_left (ht.dist_le_mul x hx y hy) (mul_pos hc hr).le]
#print axioms parallelSlope
#print axioms transverseDirection
#print axioms imageDirection

