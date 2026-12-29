import E1Stage
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def tileRange8 : Finset Z := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-3:ℤ) 3)

theorem tileLength8 {S : Set Plane} {A : ℝ} (hA : 0 ≤ A)
    (h : μH[1] S ≤ ENNReal.ofReal A) :
    μH[1] {p ∈ closedBall (0:Plane) 3 | inTile p ∈ S} ≤
      ENNReal.ofReal ((tileRange8.card:ℝ)*A) := by
  let T := fun n : Z => (fun p => p+shift n) '' S
  have sub : {p ∈ closedBall (0:Plane) 3 | inTile p ∈ S} ⊆ ⋃ n ∈ tileRange8, T n := by
    rintro p ⟨m,j⟩
    have l : ‖p‖ ≤ 3 := by simpa using mem_closedBall.mp m
    let n : Z := fun i => ⌊p i⌋
    have a (i) : |p i| ≤ 3 := (PiLp.norm_apply_le p i).trans l
    have b : n ∈ tileRange8 := by
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_Icc.mpr
      constructor
      · change -3 ≤ ⌊p i⌋
        exact Int.le_floor.mpr (by push_cast;exact (abs_le.mp (a i)).1)
      · change ⌊p i⌋ ≤ (3:ℤ)
        exact Int.floor_le_floor ((abs_le.mp (a i)).2) |>.trans (by norm_num)
    exact mem_iUnion₂.mpr ⟨n,b,inTile p,j,sub_add_cancel p (shift n)⟩
  have v (n : Z) : μH[1] (T n) ≤ ENNReal.ofReal A := by
    have lip : LipschitzWith 1 (fun p : Plane => p+shift n) := (isometry_add_right _).lipschitz
    have y := lip.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num) S
    exact le_trans (by simpa [T] using y : μH[1] (T n) ≤ μH[1] S) h
  apply (measure_mono sub).trans
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun n _ => v n)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity)]
  simp
#print axioms tileLength8

theorem translatedLevel8 {u : Plane → Plane} {A : Mat} (hs : ContDiff ℝ ∞ u)
    (hp : AffPer A u) (x : Plane) (n : Z)
    (gap : |Y (jacobian u x)| < X (jacobian u x)) :
    let f := fun p => X (jacobian u p)
    fderiv ℝ f (x+shift n) = fderiv ℝ f x := by
  intro f
  have eq : f ∘ (fun z => id z + shift n) = f :=
    funext fun z => congrArg X (translatedJac hp (hs.differentiable (by simp) z) n)
  have l : |Y (jacobian u (x+shift n))| < X (jacobian u (x+shift n)) := by
    rw [translatedJac hp (hs.differentiable (by simp) x) n];exact gap
  have d : DifferentiableAt ℝ f (x+shift n) := (levelSmoothTwo hs l).differentiableAt (by norm_num)
  have h := d.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (shift n))
  rw [eq] at h
  simpa using h.fderiv.symm
#print axioms translatedLevel8
