import JExtend
open Set MeasureTheory Filter Topology
noncomputable section
namespace Morrey

theorem glueSpeeds {S : Set ℝ} (p : ℝ → Plane) (e : Facing)
    (P : ℝ → ℝ → Prop) {a : ℝ → Z} (ma : Measurable a)
    (pieces : ∀ n : Z, ∃ (f : ℝ → Plane) (L : NNReal), LipschitzWith L f ∧
      (∀ x ∈ S, a x = n → f x = p x) ∧
      ∀ᵐ x ∂volume, x ∈ S → a x = n → P x |crossCoord e (deriv f x)|) :
    ∃ d : ℝ → ℝ, Measurable d ∧ (∀ᵐ x ∂volume, x ∈ S → P x (d x)) ∧
      ∀ T : Set ℝ, MeasurableSet T → T ⊆ S →
        volume ((crossCoord e ∘ p) '' T) ≤ ∫⁻ x in T, ENNReal.ofReal (d x) := by
  choose f L lip eq h using pieces
  let g := fun z : Z × ℝ => |crossCoord e (deriv (f z.1) z.2)|
  let d := fun x => g (a x,x)
  have mg : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    exact continuous_abs.measurable.comp ((crossMap e).continuous.measurable.comp (measurable_deriv (f n)))
  refine ⟨d,mg.comp (ma.prodMk measurable_id),?_,?_⟩
  · filter_upwards [ae_all_iff.mpr h] with x b m
    exact b (a x) m rfl
  intro T mt sub
  let B := fun n => T ∩ {x | a x = n}
  have u : T = ⋃ n, B n := by
    ext x
    simp [B]
  have mb (n) : MeasurableSet (B n) := mt.inter (ma (measurableSet_singleton n))
  have dis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j ne
    exact disjoint_left.mpr fun x m l => ne (m.2.symm.trans l.2)
  rw [u,image_iUnion,lintegral_iUnion mb dis]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun n => ?_)
  have k : EqOn (crossCoord e ∘ p) (crossCoord e ∘ f n) (B n) :=
    fun x m => congrArg _ (eq n x (sub m.1) m.2).symm
  rw [k.image_eq]
  refine (projectionSpeed e (lip n) (mb n)).trans_eq (setLIntegral_congr_fun (mb n) ?_)
  intro x m
  have l : a x = n := m.2
  simp only [d,g,l]
#print axioms glueSpeeds

