import EightSets
open Set
noncomputable section
namespace Morrey

theorem scaleSum8 (N : ℕ) :
    ∃ B > (0 : ℝ), ∀ S : Set (ℕ × ℕ), (∀ x ∈ S, x.1 ≤ x.2) →
    (∀ x ∈ S, ∀ y ∈ S, x.2-x.1 = y.2-y.1 → y.2 ≤ x.2+2*(x.2-x.1)+N) →
    Summable (fun x : S => dy8 x.val.2 / dy8 x.val.1) ∧
    (∑' x : S, dy8 x.val.2 / dy8 x.val.1) ≤ B := by
  let T := Σ k : ℕ, Fin (2*k+N+1)
  let f : T → ℝ := fun z => dy8 z.1
  have pos : ∀ z, 0 ≤ f z := by intro z; unfold f dy8; positivity
  have sm : Summable f := by
    refine (summable_sigma_of_nonneg pos).2 ⟨fun k => (hasSum_fintype _).summable, ?_⟩
    have a := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2:ℝ)) (by norm_num)
    have b := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    refine ((a.mul_left 2).add (b.mul_left ((N:ℝ)+1))).congr ?_
    intro k
    simp [f, dy8, tsum_fintype]
    <;> ring
  refine ⟨1 + ∑' z, f z, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg pos), ?_⟩
  intro S h bound
  let k : S → ℕ := fun x => x.val.2-x.val.1
  let J (n : ℕ) := {j | ∃ x : S, k x = n ∧ x.val.2 = j}
  have lo (x : S) : sInf (J (k x)) ≤ x.val.2 := Nat.sInf_le ⟨x,rfl,rfl⟩
  have hi (x : S) : x.val.2 - sInf (J (k x)) < 2*k x+N+1 := by
    obtain ⟨y,hy,ey⟩ := Nat.sInf_mem (show (J (k x)).Nonempty from ⟨_,x,rfl,rfl⟩)
    have b : x.val.2 ≤ y.val.2 + 2*k y + N := bound _ y.property _ x.property hy
    omega
  let e : S → T := fun x => ⟨k x,⟨_,hi x⟩⟩
  have inj : Function.Injective e := by
    intro x y eq
    have a : k x = k y := congrArg Sigma.fst eq
    have b : x.val.2 - sInf (J (k x)) = y.val.2 - sInf (J (k y)) :=
      congrArg (fun t : T => t.2.val) eq
    have u := lo x
    rw [a] at b u
    have v := lo y
    have hx := h _ x.property
    have hy := h _ y.property
    unfold k at a
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  have eq (x : S) : dy8 x.val.2 / dy8 x.val.1 = f (e x) :=
    (pow_sub₀ _ (by norm_num : (1/2:ℝ) ≠ 0) (h _ x.property)).symm
  have hs := (sm.comp_injective inj).congr (fun x => (eq x).symm)
  exact ⟨hs,(hs.tsum_le_tsum_of_inj e inj (fun z _ => pos z) (fun x => (eq x).le) sm).trans
    (le_add_of_nonneg_left zero_le_one)⟩
#print axioms scaleSum8
