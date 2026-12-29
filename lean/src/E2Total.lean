import E2Mass
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem totalClass8 {u : Plane → Plane} {k : NNReal} (hu : LipschitzWith k u)
    {K H : Set Plane} {c ε D : ℝ} (he : 0 < ε) (hd : 0 ≤ D)
    (hk : IsClosed K) (reg : ∀ p ∈ K, X (jacobian u p) ≤ c)
    {ρ : Measure Plane} [IsFiniteMeasure ρ] {E : Set Plane}
    {π : Plane → Plane} {side : Plane → Bool} {P : ℕ → ℕ → Set (Plane × Plane)}
    (me : MeasurableSet E) (sub : H ⊆ K) (maps : MapsTo π H E)
    (cover : ∀ p ∈ H, ∃ i j q, (p,q) ∈ P i j)
    (hit : ∀ i j o, IsSigmaCompact {s | (i,j) ∈ hits8 P π side o s})
    (ratio : ∀ i j, ∀ z ∈ P i j, dy8 j/dy8 i ≤ 1)
    (int : ∀ o, Integrable (mass8 P π side o) ρ)
    (sm : ∀ o p, Summable (fun ij : hits8 P π side o p => dy8 ij.val.2/dy8 ij.val.1))
    (cost : ∀ i j o, ∀ V : Set Plane,
      (∀ p ∈ V, π p ∈ E ∧ side p = o ∧ ∃ q, (p,q) ∈ P i j) →
      debit u c ε V ≤ D * ∫ p in E, {s | (i,j) ∈ hits8 P π side o s}.indicator
        (fun s => dy8 j/dy8 i*(alpha8 u s+dy8 j/dy8 i)) p ∂ρ) :
    debit u c ε H ≤ (D*2) * ∫ p in E, mass8 P π side true p + mass8 P π side false p ∂ρ := by
  classical
  have one (o : Bool) (V : Set Plane) (s : V ⊆ H) (v : ∀ p ∈ V, side p = o) :
      debit u c ε V ≤ (D*2) * ∫ p in E, mass8 P π side o p ∂ρ := by
    let T := fun ij : ℕ × ℕ => {p ∈ V | ∃ q, (p,q) ∈ P ij.1 ij.2}
    have cv : V ⊆ ⋃ ij, T ij := by
      intro p i
      obtain ⟨a,b,l⟩ := cover p (s i)
      exact mem_iUnion.mpr ⟨(a,b),i,l⟩
    let Y := fun ij : ℕ × ℕ => {p | ij ∈ hits8 P π side o p}
    have my (ij) : MeasurableSet (Y ij) := by
      obtain ⟨F,k,e⟩ := hit ij.1 ij.2 o
      unfold Y
      rw [← e]
      exact MeasurableSet.iUnion (fun i => (k i).measurableSet)
    let a := fun ij : ℕ × ℕ => dy8 ij.2/dy8 ij.1
    have ap (ij) : 0 < a ij := by unfold a dy8;positivity
    let f := fun ij p => (Y ij).indicator (fun _ => a ij) p
    have nn (i p) : 0 ≤ f i p := indicator_nonneg (fun _ _ => (ap i).le) _
    have ig (i) : Integrable (f i) (ρ.restrict E) :=
      (integrable_const _).indicator (my i)
    refine debitUnion8 hu he (by positivity : 0 ≤ D*2) hk reg (s.trans sub) T
      (fun i _ j => sub (s j.1)) cv f (fun i => measurable_const.indicator (my i)) ig nn
      (fun p => massSum8 P π side o p (sm o p)) (int o).integrableOn ?_
    intro i
    refine (cost i.1 i.2 o (T i) (fun p j => ⟨maps (s j.1),v p j.1,j.2⟩)).trans ?_
    rw [mul_assoc]
    conv_rhs => rhs;rw [← integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hd
    let g := (Y i).indicator (fun p => a i*(alpha8 u p+a i))
    change (∫ p in E, g p ∂ρ) ≤ _
    by_cases j : Integrable g (ρ.restrict E)
    · apply integral_mono j ((ig i).const_mul 2)
      intro p
      change g p ≤ 2*f i p
      unfold f g
      by_cases l : p ∈ Y i
      · rw [indicator_of_mem l,indicator_of_mem l]
        obtain ⟨z,w,_⟩ := l
        have b : a i ≤ 1 := ratio _ _ z w
        rw [mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith [alphaLe8 u p]) (ap i).le
      · simp [indicator_of_notMem l]
    · rw [integral_undef j]
      exact integral_nonneg fun p => mul_nonneg (by norm_num) (nn i p)
  let A := {p | side p = true}
  refine (debitCut hu hk reg he sub A).trans ?_
  rw [integral_add (int true).integrableOn (int false).integrableOn,mul_add]
  exact add_le_add (one true _ inter_subset_left (fun _ i => i.2))
    (one false _ sdiff_subset (fun _ i => Bool.eq_false_iff.mpr i.2))
#print axioms totalClass8
