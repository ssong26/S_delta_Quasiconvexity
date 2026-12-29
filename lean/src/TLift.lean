import TChart
open Set MeasureTheory
noncomputable section
namespace Morrey

def liftCell (p : ℝ → Plane) (n : Z) := {w | ∀ i, ⌊p w i⌋ = n i}
theorem liftMeas {p : ℝ → Plane} (hp : Measurable p) (n : Z) :
    MeasurableSet (liftCell p n) := by
  unfold liftCell
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have h : Measurable (fun w => p w i) :=
    (show Continuous (fun x : Plane => x i) by fun_prop).measurable.comp hp
  simp only [Int.floor_eq_iff]
  exact h measurableSet_Ico

theorem liftCover (p : ℝ → Plane) : ⋃ n : Z, liftCell p n = univ := by
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun i => ⌊p x i⌋,fun _ => rfl⟩

theorem liftUnique {p q : ℝ → Plane} {S : Set ℝ} {n : Z}
    (ℓ : ℝ → Plane) (hℓ : InjOn ℓ S)
    (N : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (cross : ∀ w ∈ S, N (ℓ w) = c ∧ N (p w-q w) ≠ 0 ∧
      ∃ a : ℝ, ℓ w = p w + a • (p w-q w)) :
    InjOn (fun w => mark (p w) (q w)) (S ∩ liftCell p n) := by
  intro x hx y hy e
  obtain ⟨t,a,b⟩ := (markSame _ _ _ _).mp e
  have z : t = 0 := by
    funext i
    have g := hx.2 i
    rw [a] at g
    change ⌊p y i + (t i : ℝ)⌋ = n i at g
    rw [Int.floor_add_intCast,hy.2 i] at g
    exact add_left_cancel (g.trans (add_zero _).symm)
  have w : shift t = 0 := by rw [z];ext i;simp [shift]
  rw [w,add_zero] at a b
  obtain ⟨l,_,r,d⟩ := cross x hx.1
  obtain ⟨m,k,s,f⟩ := cross y hy.1
  rw [a,b] at d
  rw [d,map_add,map_smul,smul_eq_mul] at l
  rw [f,map_add,map_smul,smul_eq_mul] at m
  have rs := mul_right_cancel₀ k (show r*N (p y-q y) = s*N (p y-q y) by linarith)
  exact hℓ hx.1 hy.1 (by rw [d,f,rs])

def positiveDir (d : Plane) := 0 < d 0 ∨ (d 0 = 0 ∧ 0 < d 1)
theorem orientUnique {S : ℕ → Set ℝ} {L : ℕ → ℝ → Mark}
    (h : ∀ i x, x ∈ S i → positiveDir (L i x).2) :
    ∀ i x, x ∈ S i → ∀ j y, y ∈ S j → L i x ≠ opposite (L j y) := by
  intro i x hx j y hy e
  have a := h i x hx
  have b := h j y hy
  rw [e] at a
  unfold positiveDir opposite at a
  unfold positiveDir at b
  simp only [PiLp.neg_apply] at a
  rcases a with a|⟨a,l⟩ <;> rcases b with b|⟨b,r⟩ <;> linarith
#print axioms liftMeas
#print axioms liftCover
#print axioms liftUnique
#print axioms orientUnique

theorem chartInputs {S : ℕ → Set ℝ} {L : ℕ → ℝ → Mark}
    (data : ∀ i, ∃ (V : Set ℝ) (p q ℓ : ℝ → Plane) (n : Z) (N : Plane →ₗ[ℝ] ℝ) (c : ℝ),
      MeasurableSet V ∧ Measurable p ∧ Measurable q ∧ S i = V ∩ liftCell p n ∧
      L i = (fun w => mark (p w) (q w)) ∧ InjOn ℓ V ∧
      ∀ w ∈ V, N (ℓ w) = c ∧ N (p w-q w) ≠ 0 ∧
        ∃ a : ℝ, ℓ w = p w + a • (p w-q w)) (i : ℕ) :
    MeasurableSet (S i) ∧ Measurable (L i) ∧ InjOn (L i) (S i) := by
  obtain ⟨V,p,q,ℓ,n,N,c,m,a,b,s,l,j,h⟩ := data i
  rw [s,l]
  exact ⟨m.inter (liftMeas a n),(projC.measurable.comp a).prodMk (a.sub b),liftUnique ℓ j N c h⟩
#print axioms chartInputs
