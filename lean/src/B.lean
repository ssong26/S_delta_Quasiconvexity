import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def cell : Set Plane := {x | ∀ i, x i ∈ Set.Icc (0:ℝ) 1}
abbrev μ := (volume : Measure Plane).restrict cell
abbrev H := Lp ℝ 2 μ

theorem projection (C : Set H) (hne : C.Nonempty) (hcl : IsClosed C)
    (hcv : Convex ℝ C) (η : H) :
    ∃ ζ ∈ C, ∀ ξ ∈ C, (∫ x, (η x - ζ x) * (ξ x - ζ x) ∂μ) ≤ 0 := by
  obtain ⟨ζ,hζ,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv η
  refine ⟨ζ,hζ,fun ξ hξ => ?_⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero hcv hζ).mp hmin ξ hξ
  rw [MeasureTheory.L2.inner_def] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [Lp.coeFn_sub η ζ, Lp.coeFn_sub ξ ζ] with x hx hy
  rw [hx, hy]
  simp [mul_comm]
#print axioms projection
theorem rademacher (f : Plane → ℝ) {K : NNReal} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := hf.ae_differentiableAt
#print axioms rademacher


open Filter Topology

abbrev Z := Fin 2 → ℤ
def shift (n : Z) : Plane := WithLp.toLp 2 (fun i => (n i : ℝ))
def Per (f : Plane → ℝ) := ∀ x n, f (x + shift n) = f x
def W (p : Plane) (f : Plane → ℝ) (x : Plane) := ⟪p,x⟫ + f x
def Good (p : Plane) (f : Plane → ℝ) :=
  Continuous f ∧ Per f ∧ LipschitzWith 1 (W p f)
def feasible (p : Plane) : Set H := {u | ∃ f, Good p f ∧ (u : H) =ᵐ[μ] f}
theorem good_shift {p : Plane} {f : Plane → ℝ} (hf : Good p f) (a : Plane) :
    Good p (fun x => f (x+a)) := by
  refine ⟨hf.1.comp (continuous_id.add continuous_const),fun x n => ?_,?_⟩
  · dsimp only; rw [add_right_comm,hf.2.1]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hf.2.2.dist_le_mul (x+a) (y+a)
    rw [dist_add_right, Real.dist_eq] at h
    rw [Real.dist_eq]
    unfold W at *
    rw [inner_add_right,inner_add_right] at h
    convert h using 1
    congr 1
    ring
theorem nonemptyC (p : Plane) (hp : ‖p‖ ≤ 1) : (feasible p).Nonempty := by
  refine ⟨0,fun _ => 0,⟨continuous_const,fun _ _ => rfl,?_⟩,Lp.coeFn_zero _ _ _⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [W,add_zero,← inner_sub_right,NNReal.coe_one,one_mul,dist_eq_norm]
  exact (norm_inner_le_norm (𝕜 := ℝ) p (x-y)).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
theorem convexC (p : Plane) : Convex ℝ (feasible p) := by
  rintro u ⟨f,hf,ef⟩ v ⟨g,hg,eg⟩ a b ha hb hab
  refine ⟨fun x => a*f x+b*g x,⟨(continuous_const.mul hf.1).add (continuous_const.mul hg.1),
    fun x n => by dsimp only; rw [hf.2.1,hg.2.1],?_⟩,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hf.2.2.dist_le_mul x y
    have k := hg.2.2.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,W,abs_le] at *
    obtain ⟨h₁,h₂⟩ := h
    obtain ⟨k₁,k₂⟩ := k
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left k₁ hb,
      mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_left k₂ hb,
      congrArg (fun t : ℝ => t*(⟪p,x⟫-⟪p,y⟫)) hab,congrArg (fun t : ℝ => t*dist x y) hab]
  · filter_upwards [Lp.coeFn_add (a • u) (b • v),Lp.coeFn_smul a u,Lp.coeFn_smul b v,ef,eg] with x h i j k l
    rw [h,Pi.add_apply,i,j,Pi.smul_apply,Pi.smul_apply,k,l]; rfl
theorem cellMeas : MeasurableSet cell := by
  unfold cell
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (by fun_prop)
theorem transfer {P : Plane → Prop} (h : ∀ᵐ x ∂μ, P x)
    (hs : ∀ x n, P (x+shift n) → P x) : ∀ᵐ x ∂volume, P x := by
  have he := (ae_restrict_iff' cellMeas).mp h
  have ht : ∀ n : Z, ∀ᵐ x ∂volume, x+shift n ∈ cell → P (x+shift n) :=
    fun n => (measurePreserving_add_right volume (shift n)).quasiMeasurePreserving.ae he
  filter_upwards [ae_all_iff.mpr ht] with x hx
  let n : Z := fun i => -⌊x i⌋
  apply hs x n
  apply hx n
  intro i
  change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Set.Icc (0:ℝ) 1
  rw [Int.cast_neg,← sub_eq_add_neg]
  exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem closedC (p : Plane) : IsClosed (feasible p) := by
  refine IsSeqClosed.isClosed fun u v hu hv => ?_
  choose f hf ef using (show ∀ i, ∃ f, Good p f ∧ u i =ᵐ[μ] f from hu)
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have ht : ∀ᵐ x ∂μ, Tendsto (fun i => f (s i) x) atTop (𝓝 (v x)) := by
    filter_upwards [hs,ae_all_iff.mpr ef] with x h e
    exact h.congr' (Eventually.of_forall fun i => e (s i))
  have hd : ∀ᵐ x ∂volume, CauchySeq (fun i => f (s i) x) := by
    apply transfer (ht.mono fun x h => h.cauchySeq)
    intro x n h
    simp only [(hf _).2.1 x n] at h
    exact h
  let w := fun i => W p (f (s i))
  have lip (i : ℕ) (x y : Plane) : dist (w i x) (w i y) ≤ dist x y := by
    simpa using (hf (s i)).2.2.dist_le_mul x y
  have hall (x : Plane) : CauchySeq (fun i => w i x) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨y,hy,hc⟩ := Metric.dense_iff.mp (Measure.dense_of_ae hd) x (ε/3) (by positivity)
    rw [Metric.mem_ball] at hy
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc (ε/3) (by positivity)
    refine ⟨N,fun i hi j hj => ?_⟩
    have hh : dist (w i y) (w j y) < ε/3 := by
      simpa only [w,W,dist_add_left] using hN i hi j hj
    calc
      _ ≤ dist (w i x) (w i y) + dist (w i y) (w j x) := dist_triangle _ _ _
      _ ≤ dist x y + (dist (w i y) (w j y) + dist y x) :=
        add_le_add (lip i x y) ((dist_triangle _ (w j y) _).trans (add_le_add le_rfl (lip j y x)))
      _ < ε := by rw [dist_comm x y]; linarith
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hall x)
  have gl : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using le_of_tendsto ((hg x).dist (hg y)) (Eventually.of_forall fun i => lip i x y)
  let z := fun x => g x - ⟪p,x⟫
  have tz (x) : Tendsto (fun i => f (s i) x) atTop (𝓝 (z x)) := by
    simpa [w,W,z] using (hg x).sub_const ⟪p,x⟫
  refine ⟨z,⟨gl.continuous.sub (continuous_const.inner continuous_id),?_,?_⟩,?_⟩
  · intro x n
    exact tendsto_nhds_unique ((tz (x+shift n)).congr' (Eventually.of_forall fun i =>
      (hf (s i)).2.1 x n)) (tz x)
  · have e : W p z = g := by ext x; unfold W z; ring
    exact e.symm ▸ gl
  · filter_upwards [ht] with x h
    exact tendsto_nhds_unique h (tz x)
#print axioms good_shift
#print axioms nonemptyC
#print axioms convexC
#print axioms cellMeas
#print axioms transfer
#print axioms closedC

theorem compactCell : IsCompact cell := by
  have eq : cell = WithLp.toLp 2 '' Set.Icc (0 : Fin 2 → ℝ) (fun _ => 1) := by
    ext x
    constructor
    · intro h
      exact ⟨x.ofLp,⟨fun i => (h i).1,fun i => (h i).2⟩,rfl⟩
    · rintro ⟨f,⟨a,b⟩,rfl⟩ i
      exact ⟨a i,b i⟩
  rw [eq]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)
instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact compactCell.measure_lt_top
theorem inH {f : Plane → ℝ} (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C,hC⟩ := compactCell.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable C ((ae_restrict_mem cellMeas).mono hC)).mono_exponent (by simp)
theorem projectGood {p : Plane} (hp : ‖p‖ ≤ 1) {η : Plane → ℝ} (he : Continuous η) :
    ∃ ζ, Good p ζ ∧ ∀ ξ, Good p ξ →
      (∫ x, (η x - ζ x) * (ξ x - ζ x) ∂μ) ≤ 0 := by
  obtain ⟨u,⟨ζ,hζ,eu⟩,h⟩ := projection _ (nonemptyC p hp) (closedC p) (convexC p) ((inH he).toLp η)
  refine ⟨ζ,hζ,fun ξ hξ => ?_⟩
  have eq := (inH hξ.1).coeFn_toLp
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h _ ⟨ξ,hξ,eq⟩)
  filter_upwards [eq,eu,(inH he).coeFn_toLp] with x a b c
  rw [a,b,c]
#print axioms compactCell
#print axioms inH
#print axioms projectGood

