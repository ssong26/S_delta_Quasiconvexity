import ScaleBounds8
open Set MeasureTheory
noncomputable section
namespace Morrey

set_option maxHeartbeats 1000000 in
theorem hitsEstimate8 {ω D a : ℝ} (ho : 0 < ω) (hD : 0 < D) (ha : 0 < a) :
    ∃ B > (0:ℝ), ∀ (P : ℕ → ℕ → Set (Plane × Plane)) (π : Plane → Plane)
      (side : Plane → Bool) (o : Bool) (ρ : Measure Plane) [IsFiniteMeasure ρ]
      (b : Plane → ℝ) (g : Plane × Plane → ℝ) (w : Plane → ℝ),
      (∀ i j, IsSigmaCompact {s | (i,j) ∈ hits8 P π side o s}) →
      (∀ i j, ∀ z ∈ P i j, b z.1 ≤ g z ∧ b z.1 ∈ bin8 j ∧ g z ∈ bin8 i ∧
        |b z.1-w (π z.1)*dist z.1 (π z.1)| ≤ w (π z.1)*dist z.1 (π z.1)/10) →
      (∀ i j i' j', ∀ z ∈ P i j, ∀ z' ∈ P i' j', side z.1 = o → side z'.1 = o →
        π z.1 = π z'.1 → dist z'.1 (π z.1) ≤ ω * dist z.1 (π z.1) →
        if o then a*g z*dist z.1 (π z.1)^2 < g z'*dist z'.1 (π z.1)^2
        else (b z.1)^2 ≤ D*g z*g z') →
      Integrable (mass8 P π side o) ρ ∧
      (∀ s, Summable (fun ij : hits8 P π side o s => dy8 ij.val.2/dy8 ij.val.1) ∧
        mass8 P π side o s ≤ B) := by
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ω/6) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨A,hA,away⟩ := sumAway8 J (by positivity : 0 < 4*D)
  obtain ⟨T,hT,tow⟩ := sumToward8 J (by positivity : 0 < 72/a)
  refine ⟨max A T,lt_max_of_lt_left hA,?_⟩
  intro P π side o ρ _ b g w meas sel pair
  suffices H : ∀ s, Summable (fun ij : hits8 P π side o s => dy8 ij.val.2/dy8 ij.val.1) ∧
      mass8 P π side o s ≤ max A T from
    ⟨integrableHits8 P π side o ρ meas (fun s => (H s).2),H⟩
  intro s
  let S := hits8 P π side o s
  have order : ∀ x ∈ S, x.1 ≤ x.2 := by
    rintro x ⟨z,hz,_⟩
    obtain ⟨h,u,v,e⟩ := sel _ _ z hz
    exact (hitBounds8 h u v e).1
  have aux : ∀ x ∈ S, ∀ y ∈ S, x.2+J ≤ y.2 →
      if o then dy8 y.2 / dy8 y.1 ≤ (72/a)*dy8 (y.2-x.2)^3
      else dy8 x.2^2 ≤ 4*D*dy8 x.1*dy8 y.1 := by
    rintro x ⟨z,hz,ez,oz⟩ y ⟨v,hv,ev,ov⟩ h
    obtain ⟨l,u,t,e⟩ := sel _ _ z hz
    obtain ⟨l',u',t',e'⟩ := sel _ _ v hv
    have eq := ez.trans ev.symm
    rw [← eq] at e'
    obtain ⟨_,r,_,m,n⟩ := hitBounds8 l u t e
    obtain ⟨_,_,r',_,n'⟩ := hitBounds8 l' u' t' e'
    have p : 0 < dy8 x.2 := by unfold dy8; positivity
    have q : 0 < w (π z.1)*dist z.1 (π z.1) := by linarith
    have hw := pos_of_mul_pos_left q dist_nonneg
    have hd := pos_of_mul_pos_right q hw.le
    have L : dy8 (y.2-x.2) ≤ dy8 J :=
      (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)).2 (by omega)
    change dy8 J < _ at hJ
    obtain ⟨d,d'⟩ := hitRatio8 (ω := ω) (by omega) r r' hw (by linarith)
    have test := pair _ _ _ _ z hz v hv oz ov eq d'
    split at test <;> rename_i O
    · rw [if_pos O]
      exact hitCube8 (by omega) ha (le_trans (show dy8 x.2 ≤ dy8 x.1 from (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)).2 (order x ⟨z,hz,ez,oz⟩)) m) n' hd dist_nonneg d test
    · rw [if_neg O]
      have j : dy8 x.2 / 2 < b z.1 := by simpa [dy8,pow_succ,div_eq_mul_inv] using u.1
      have k : 0 < g v := lt_of_lt_of_le (lt_trans (by unfold dy8; positivity) u'.1) l'
      have bound := mul_le_mul n n' k.le (by unfold dy8; positivity)
      nlinarith only [test,mul_le_mul_of_nonneg_left bound hD.le,
        pow_le_pow_left₀ (half_pos p).le j.le 2]
  cases o
  · obtain ⟨h,l⟩ := away S order (by simpa using aux)
    exact ⟨h,l.trans (le_max_left _ _)⟩
  · obtain ⟨h,l⟩ := tow S order (by simpa using aux)
    exact ⟨h,l.trans (le_max_right _ _)⟩
#print axioms hitsEstimate8
