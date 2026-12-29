import D2
import DNorm
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey
def PerSet (K : Set Plane) : Prop := ∀ x ∈ K, ∀ n : Z, x+shift n ∈ K
def AffPer (A : Mat) (u : Plane → Plane) : Prop :=
  ∀ x n, u (x+shift n) = u x + action A (shift n)
def lattice : AddSubgroup Plane where
  carrier := Set.range shift
  zero_mem' := ⟨0,by ext i;simp [shift]⟩
  add_mem' := by rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩;exact ⟨n+m,shiftAdd n m⟩
  neg_mem' := by rintro _ ⟨n,rfl⟩;exact ⟨-n,by ext i;simp [shift]⟩

theorem periodicExtension (A : Mat) (ha : X A ≤ 1) (c : NNReal) (hc : 1 < c)
    (K : Set Plane) (hk : PerSet K) (u : Plane → Plane) (hu : AffPer A u)
    (hl : LipschitzOnWith c u K) :
    ∃ v : Plane → Plane, LipschitzWith c v ∧ EqOn v u K ∧ AffPer A v := by
  let s := (fun x => (x,u x)) '' K
  have hs : compatible lattice (action A).toLinearMap c s := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact hl.dist_le_mul x hx y hy
    · rintro _ ⟨x,hx,rfl⟩ t ht
      obtain ⟨n,rfl⟩ := (show t ∈ Set.range shift from ht)
      exact ⟨x+shift n,hk _ hx n,by dsimp;rw [hu]⟩
  have hA : LipschitzWith c (action A) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact (spectral A c c.coe_nonneg).mpr (ha.trans (by exact_mod_cast hc.le)) _
  by_cases empty : K = ∅
  · subst K
    exact ⟨action A,hA,fun _ hx => False.elim hx,fun x n => map_add (action A) x (shift n)⟩
  obtain ⟨v,hv,he,hp⟩ := extendGraph lattice (action A).toLinearMap c hA s hs
  exact ⟨v,hv,fun x hx => he (x,u x) ⟨x,hx,rfl⟩,fun x n => hp x _ ⟨n,rfl⟩⟩

def deform (A : Mat) (φ : Plane → Plane) (x : Plane) := action A x + φ x
def perPart (A : Mat) (v : Plane → Plane) (x : Plane) := v x - action A x
theorem deformPer (A : Mat) {φ : Plane → Plane} (hp : Periodic2 φ) : AffPer A (deform A φ) := by
  intro x n
  unfold deform
  rw [map_add,hp,add_right_comm]
theorem partPer {A : Mat} {v : Plane → Plane} (hp : AffPer A v) :
    Periodic2 (perPart A v) := by
  intro x n
  unfold perPart
  rw [hp,map_add,add_sub_add_right_eq_sub]
theorem jacDeform (A : Mat) {φ : Plane → Plane} {k : NNReal} (hl : LipschitzWith k φ) :
    jacobian (deform A φ) =ᵐ[μ] fun x => A+jacobian φ x := by
  filter_upwards [ae_restrict_of_ae (hl.ae_differentiableAt (μ := volume))] with x h
  have hd := ((action A).hasFDerivAt (x := x)).add h.hasFDerivAt
  have e : fderiv ℝ (deform A φ) x = action A + fderiv ℝ φ x := hd.fderiv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian,e,action,pair,e0,e1]
theorem jacBound {v : Plane → Plane} {c : NNReal} (hv : LipschitzWith c v) (x : Plane) :
    X (jacobian v x) ≤ c := by
  let B := fderiv ℝ v x
  have eq (z : Plane) : action (jacobian v x) z = B z := by
    have e : z 0 • e0 + z 1 • e1 = z := by
      ext i;fin_cases i <;> simp [e0,e1,pair]
    conv => rhs;rw [← e]
    rw [map_add,map_smul,map_smul]
    ext i
    fin_cases i <;> simp [B,action,pair,jacobian] <;> ring
  apply (spectral _ _ c.coe_nonneg).mp
  intro z
  rw [eq]
  exact (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lipschitz ℝ hv) (norm_nonneg _))
#print axioms periodicExtension
#print axioms deformPer
#print axioms partPer
#print axioms jacDeform
#print axioms jacBound


