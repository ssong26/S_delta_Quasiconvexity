import B
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey
theorem zeroDeriv {h : Plane → ℝ} {K : NNReal} (hh : LipschitzWith K h) :
    ∀ᵐ x ∂volume, h x = 0 → fderiv ℝ h x = 0 := by
  let g := fun x => ‖h x‖
  have hg : LipschitzWith K g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (dist_norm_norm_le (h x) (h y)).trans (hh.dist_le_mul _ _)
  filter_upwards [rademacher h hh,rademacher g hg] with x a b e
  have l : IsLocalMin g x := Eventually.of_forall fun y => by simp [g,e]
  have m : IsLocalMin (g+h) x := Eventually.of_forall fun y => by
    simp only [Pi.add_apply,g,e,abs_zero,add_zero,Real.norm_eq_abs]
    linarith [neg_le_abs (h y)]
  simpa [fderiv_add b a,l.fderiv_eq_zero] using m.fderiv_eq_zero
#print axioms zeroDeriv

theorem coneGap {w h : Plane → ℝ} {x : Plane} (hw : LipschitzWith 1 w)
    (hd : DifferentiableAt ℝ w x) (hn : ‖fderiv ℝ w x‖ < 1)
    (hc : Continuous h) (hx : 0 < h x) :
    ∃ s > 0, ∀ y, h y ≤ 0 → w x + s - dist x y ≤ w y := by
  let r := (1-‖fderiv ℝ w x‖)/2
  have hr : 0 < r := by unfold r; linarith
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp
    (((hasFDerivAt_iff_isLittleO.mp hd.hasFDerivAt).bound hr).and
      (hc.continuousAt.eventually (lt_mem_nhds hx)))
  let t := δ/2
  have ht : 0 < t := by unfold t; linarith
  refine ⟨r*t,mul_pos hr ht,fun y hy => ?_⟩
  have hl : δ ≤ dist x y := le_of_not_gt fun hlt =>
    (not_lt.mpr hy) (H (y := y) (by rwa [dist_comm])).2
  have hp := hδ.trans_le hl
  obtain ⟨z,hz,hzy⟩ := exists_dist_eq x y
    (show 0 ≤ 1-t/dist x y by rw [sub_nonneg,div_le_iff₀ hp]; unfold t; linarith)
    (div_nonneg ht.le hp.le) (by ring)
  rw [div_mul_cancel₀ _ hp.ne'] at hz
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at hzy
  have hz' : dist z x < δ := by rw [dist_comm,hz];unfold t;linarith
  have e := (H hz').1
  have b := (fderiv ℝ w x).le_opNorm (z-x)
  have a := hw.dist_le_mul z y
  have eq : ‖z-x‖ = t := by rw [← dist_eq_norm,dist_comm,hz]
  simp only [Real.norm_eq_abs,eq,Real.dist_eq,NNReal.coe_one,one_mul,hzy,abs_le] at e b a
  unfold r at *
  linarith
theorem shiftAdd (n m : Z) : shift (n+m) = shift n + shift m := by
  ext i
  change (((n i + m i : ℤ) : ℝ)) = (n i : ℝ) + m i
  exact Int.cast_add _ _
theorem bump {p : Plane} {f h : Plane → ℝ} {x : Plane} (hf : Good p f)
    (hh : Per h) {s : ℝ} (hs : 0 < s)
    (hg : ∀ y, h y ≤ 0 → W p f x + s - dist x y ≤ W p f y) :
    ∃ g, Good p g ∧ f x < g x ∧ ∀ y, 0 ≤ h y * (g y - f y) := by
  let w := W p f
  let D := fun y => insert (0:ℝ) (Set.range fun n : Z =>
    w x + s - dist x (y+shift n) - w (y+shift n))
  let d := fun y => sSup (D y)
  have ne (y) : (D y).Nonempty := ⟨0,Or.inl rfl⟩
  have bd (y) : BddAbove (D y) := by
    refine ⟨s,?_⟩
    rintro t (rfl|⟨n,rfl⟩)
    · exact hs.le
    · have l : w x - w (y+shift n) ≤ dist x (y+shift n) := by
        simpa [Real.dist_eq] using (le_abs_self _).trans (show |w x - w (y+shift n)| ≤ _ from
          by simpa [Real.dist_eq,w] using hf.2.2.dist_le_mul x (y+shift n))
      linarith
  have dn (y) : 0 ≤ d y := le_csSup (bd y) (Or.inl rfl)
  have per : Per d := by
    intro y m
    unfold d
    congr 1
    ext a
    simp only [D,Set.mem_insert_iff,Set.mem_range,add_assoc,← shiftAdd]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨n,rfl⟩; exact ⟨m+n,rfl⟩
    · rintro ⟨n,rfl⟩; exact ⟨n-m,by rw [add_sub_cancel]⟩
  have aux (y z : Plane) : w y + d y - (w z + d z) ≤ dist y z := by
    suffices d y ≤ dist y z + w z + d z - w y by linarith
    apply csSup_le (ne y)
    rintro t (rfl|⟨n,rfl⟩)
    · have a := hf.2.2.dist_le_mul y z
      simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_le] at a
      unfold w; linarith [dn z]
    · have b : w x + s - dist x (z+shift n) - w (z+shift n) ≤ d z :=
        le_csSup (bd z) (Or.inr ⟨n,rfl⟩)
      have l := dist_triangle x (y+shift n) (z+shift n)
      rw [dist_add_right] at l
      simp only [w,W,inner_add_right,hf.2.1 y n,hf.2.1 z n] at b ⊢
      linarith
  let g := fun y => f y + d y
  have gl : LipschitzWith 1 (W p g) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
    have a := aux y z
    have b := aux z y
    rw [dist_comm] at b
    unfold w W at a b
    unfold W g
    constructor <;> linarith
  have gc : Continuous g := by
    have eq : g = fun y => W p g y - ⟪p,y⟫ := by ext y; unfold W; ring
    rw [eq]; exact gl.continuous.sub (continuous_const.inner continuous_id)
  refine ⟨g,⟨gc,fun y n => by unfold g;rw [hf.2.1,per],gl⟩,?_,?_⟩
  · have a : w x+s-dist x (x+shift 0)-w (x+shift 0) ≤ d x :=
      le_csSup (bd x) (Or.inr ⟨0,rfl⟩)
    have ez : shift 0 = 0 := by ext i; simp [shift]
    rw [ez,add_zero,dist_self] at a
    unfold g; linarith
  · intro y
    unfold g
    rw [add_sub_cancel_left]
    by_cases hy : 0 ≤ h y
    · exact mul_nonneg hy (dn y)
    have eq : d y ≤ 0 := by
      apply csSup_le (ne y)
      rintro t (rfl|⟨n,rfl⟩)
      · exact le_rfl
      · exact sub_nonpos.mpr (hg _ (by rw [hh]; exact le_of_not_ge hy))
    rw [le_antisymm eq (dn y),mul_zero]
#print axioms coneGap
#print axioms shiftAdd
#print axioms bump

theorem noPositive {p : Plane} {f h : Plane → ℝ} (hf : Good p f)
    (hp : Per h) (hc : Continuous h)
    (hv : ∀ g, Good p g → (∫ y, h y * (g y - f y) ∂μ) ≤ 0)
    {x : Plane} (hd : DifferentiableAt ℝ (W p f) x) (hn : ‖fderiv ℝ (W p f) x‖ < 1) :
    h x ≤ 0 := by
  by_contra! hx
  obtain ⟨s,hs,hg⟩ := coneGap hf.2.2 hd hn hc hx
  obtain ⟨g,G,a,b⟩ := bump hf hp hs hg
  let F := fun y => h y * (g y - f y)
  have c : Continuous F := hc.mul (G.1.sub hf.1)
  have e : F =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg (show 0 ≤ F from b)
    ((inH c).integrable (by norm_num))).mp (le_antisymm (hv g G) (integral_nonneg b))
  have t : ∀ᵐ y ∂volume, F y = 0 := by
    apply transfer e
    intro y n
    unfold F
    rw [hp,G.2.1,hf.2.1]; exact id
  have eq : F = fun _ => 0 := Continuous.ext_on (Measure.dense_of_ae t) c continuous_const
    (fun _ H => H)
  exact (mul_pos hx (sub_pos.mpr a)).ne' (congrFun eq x)
theorem negGood {p : Plane} {f : Plane → ℝ} (hf : Good p f) : Good (-p) (-f) := by
  refine ⟨hf.1.neg,fun x n => by simp only [Pi.neg_apply,hf.2.1 x n],?_⟩
  have e : W (-p) (-f) = -W p f := by ext x; simp [W,inner_neg_left];ring
  rw [e]
  exact hf.2.2.neg
theorem saturation {p : Plane} {f h : Plane → ℝ} (hf : Good p f)
    (hp : Per h) (hc : Continuous h)
    (hv : ∀ g, Good p g → (∫ y, h y * (g y - f y) ∂μ) ≤ 0)
    {x : Plane} (hd : DifferentiableAt ℝ (W p f) x) (hn : ‖fderiv ℝ (W p f) x‖ < 1) :
    h x = 0 := by
  have e : W (-p) (-f) = -W p f := by ext y; simp [W,inner_neg_left];ring
  have n : -h x ≤ 0 := by
    apply noPositive (negGood hf) (h := -h) (fun y m => by simp only [Pi.neg_apply,hp y m]) hc.neg
    · intro g hg
      have t := negGood hg
      rw [neg_neg] at t
      convert hv (-g) t using 1
      apply integral_congr_ae
      filter_upwards with y
      simp only [Pi.neg_apply]; ring
    · rw [e]; exact hd.neg
    · rw [e,fderiv_neg,norm_neg]; exact hn
  exact le_antisymm (noPositive hf hp hc hv hd hn) (neg_nonpos.mp n)
#print axioms noPositive
#print axioms negGood
#print axioms saturation

theorem goodLip {p : Plane} {f : Plane → ℝ} (hf : Good p f) :
    LipschitzWith (1 + ‖p‖₊) f := by
  have hp : LipschitzWith ‖p‖₊ (fun x : Plane => ⟪p,x⟫) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← inner_sub_right,dist_eq_norm]
    exact norm_inner_le_norm _ _
  simpa [W] using hf.2.2.sub hp
def grad (f : Plane → ℝ) (x : Plane) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x)
theorem A2i {p : Plane} {η ζ : Plane → ℝ} {K : NNReal}
    (he : LipschitzWith K η) (hp : Per η) (hf : Good p ζ)
    (hv : ∀ g, Good p g → (∫ y, (η y - ζ y) * (g y - ζ y) ∂μ) ≤ 0) :
    ∀ᵐ x ∂volume, (grad (W p ζ) x = grad (W p η) x ∧ ‖grad (W p ζ) x‖ ≤ 1) ∨
      ‖grad (W p ζ) x‖ = 1 := by
  let h := fun y => η y - ζ y
  have hl := he.sub (goodLip hf)
  have ph : Per h := fun y n => by unfold h; rw [hp,hf.2.1]
  filter_upwards [rademacher _ hf.2.2,zeroDeriv hl,rademacher _ hl] with x a b c
  have bound : ‖fderiv ℝ (W p ζ) x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ hf.2.2
  unfold grad
  rw [LinearIsometryEquiv.norm_map]
  rcases bound.eq_or_lt with eq|lt
  · exact Or.inr eq
  have z := b (saturation hf ph hl.continuous hv a lt)
  have e : W p η = W p ζ + h := by ext y; simp [h,W]
  rw [e,fderiv_add a c,z,add_zero]
  exact Or.inl ⟨rfl,lt.le⟩
#print axioms goodLip
#print axioms A2i

