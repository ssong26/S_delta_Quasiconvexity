import GPert
import GOp
import GSard
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey
variable {u : Plane → Plane}
attribute [local irreducible] pert emb wave

/-- the perturbed map -/
def bend' (u : Plane → Plane) (w : Par) (x : Plane) : Plane := u x+pert w x
/-- its gradient as a function of point and parameter -/
def grd (u : Plane → Plane) (z : Plane × Par) : Op := fderiv ℝ (bend' u z.2) z.1

theorem pertOneSmooth (w : Par) : ContDiff ℝ ∞ (pert w) :=
  ContDiff.comp (g := fun z : Plane × Par => pert z.2 z.1) (f := fun x : Plane => (x,w)) pertSmooth
    (contDiff_id.prodMk contDiff_const)
theorem bendSmooth (hs : ContDiff ℝ ∞ u) (w : Par) : ContDiff ℝ ∞ (bend' u w) := hs.add (pertOneSmooth w)
theorem grdSmooth (hs : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (grd u) := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (z : Plane × Par) (x : Plane) => bend' u z.2 x) :=
    (hs.comp contDiff_snd).add (ContDiff.comp (g := fun z : Plane × Par => pert z.2 z.1)
      (f := fun q : (Plane × Par) × Plane => (q.2,q.1.2)) pertSmooth (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
  exact ContDiff.fderiv h contDiff_fst (by simp)

theorem grdSlice (hs : ContDiff ℝ ∞ u) (w w' : Par) (s : ℝ) (x : Plane) :
    grd u (x,w+s • w') = grd u (x,w)+s • fderiv ℝ (pert w') x := by
  have e : bend' u (w+s • w') = fun x => bend' u w x+s • pert w' x := by
    funext x;unfold bend';rw [pertAdd,add_assoc]
  unfold grd
  dsimp only
  rw [e]
  have a := ((bendSmooth hs w).differentiable (by simp)) x
  have b := ((pertOneSmooth w').differentiable (by simp)) x
  exact (a.hasFDerivAt.add (b.hasFDerivAt.const_smul s)).fderiv

theorem dirDeriv {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : V × W → F} {p : V} {w w' : W}
    (d : DifferentiableAt ℝ G (p,w)) {v : F} (h : HasDerivAt (fun s : ℝ => G (p,w+s • w')) v 0) :
    fderiv ℝ G (p,w) (0,w') = v := by
  have z0 : ((p,w+(0:ℝ) • w') : V × W) = (p,w) := by rw [zero_smul,add_zero]
  have l : HasDerivAt (fun s : ℝ => ((p,w+s • w') : V × W)) (0,w') 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w').const_add w
  have a : HasFDerivAt G (fderiv ℝ G (p,w)) (p,w+(0:ℝ) • w') := by rw [z0];exact d.hasFDerivAt
  exact (a.comp_hasDerivAt 0 l).unique h

theorem lineDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : F) :
    HasDerivAt (fun s : ℝ => a+s • b) b 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a

theorem planeSum (v : Plane) : v 0 • e0+v 1 • e1 = v := by ext i;fin_cases i <;> simp [e0,e1,pair]

/-- zeros of a linear function of the gradient are countable -/
theorem linearZeros (hs : ContDiff ℝ ∞ u) (l : Op →L[ℝ] Plane) (sur : Function.Surjective l) :
    ∀ᵐ w : Par, {p : Plane | l (grd u (p,w)) = 0}.Countable := by
  have sG : ContDiff ℝ ∞ (fun z => l (grd u z)) := l.contDiff.comp (grdSmooth hs)
  have := genericZeros (V := Plane) (volume : Measure Par) rfl (O := univ) (fun z => l (grd u z))
    (fun z _ _ => (sG.of_le (by simp)).contDiffAt) (by
      rintro ⟨p,w⟩ _ _ v
      obtain ⟨T,rfl⟩ := sur v
      obtain ⟨w₁,h₁⟩ := pertOne p e0 ((2*Real.pi)⁻¹ • T e0)
      obtain ⟨w₂,h₂⟩ := pertOne p e1 ((2*Real.pi)⁻¹ • T e1)
      refine ⟨(0,w₁+(1:ℝ) • w₂),dirDeriv ((sG.differentiable (by simp)) _) ?_⟩
      have g : fderiv ℝ (pert (w₁+(1:ℝ) • w₂)) p = T := by
        have e : pert (w₁+(1:ℝ) • w₂) = fun x => wave p e0 x • ((2*Real.pi)⁻¹ • T e0)+wave p e1 x • ((2*Real.pi)⁻¹ • T e1) := by
          funext x;rw [pertAdd,h₁,h₂,one_smul]
        have d (v) : DifferentiableAt ℝ (wave p v) p := ((waveSmooth p v).differentiable (by simp)) p
        rw [e,fderiv_fun_add ((d _).smul_const _) ((d _).smul_const _),fderiv_smul_const (d _),fderiv_smul_const (d _)]
        ext1 h
        change fderiv ℝ (wave p e0) p h • ((2*Real.pi)⁻¹ • T e0)+fderiv ℝ (wave p e1) p h • ((2*Real.pi)⁻¹ • T e1) = T h
        have pi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        rw [waveGrad,waveGrad]
        conv_rhs => rw [← planeSum h,map_add,map_smul,map_smul]
        rw [smul_smul,smul_smul]
        congr 2 <;> simp [e0,e1,pair] <;> field_simp
      have : (fun s : ℝ => l (grd u (p,w+s • (w₁+(1:ℝ) • w₂)))) = fun s => l (grd u (p,w))+s • l T := by
        funext s;rw [grdSlice hs,g,map_add,map_smul]
      rw [this];exact lineDeriv _ _)
  filter_upwards [this] with w h
  simpa using h
#print axioms linearZeros
