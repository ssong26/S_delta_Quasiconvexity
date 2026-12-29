import D8Caps
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

theorem stripCover8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {η g C : ℝ} (he : 0 < η) (hg : 0 < g) (hp : 0 ≤ C) (big : 24 ≤ g*C^2) :
    ∃ N : ℕ, ∀ (K S : Set Plane) (c ε β G s : ℝ), IsClosed K → S ⊆ cell →
    0 < G → 0 < s → ε < c →
    (∀ p ∈ S, X (jacobian u p) ≤ c ∧ g ≤ X (jacobian u p)-|Y (jacobian u p)|) →
    (∀ p ∈ S, ∀ x ∈ S, dist x p ≤ 2*(η*G) → dist (fderiv ℝ u x) (fderiv ℝ u p) ≤ G) →
    (∀ x ∈ S, ∃ q, (x,q) ∈ pairs8 u c ε β K ∧ tilt u c x q ≤ G ∧
      ∀ e : Plane, ‖e‖ = 1 → dist e (rayDir x q) ≤ η*Real.sqrt G →
      ∀ t ∈ Icc s (η*G), x-t • e ∉ K) →
    volume.real S ≤ (N*9*s/(η*G))*volume.real (⋃ p ∈ S, closedBall p (η*G)) := by
  classical
  obtain ⟨N,net⟩ := directionNet8 C he
  refine ⟨N+N,?_⟩
  intro K S c ε β G s hk sub pos ps ec reg lip hit
  apply packedArea8 hk sub (by positivity) ps
  intro p i
  obtain ⟨xc,gap⟩ := reg p i
  have xp : 0 < X (jacobian u p) := by linarith [abs_nonneg (Y (jacobian u p))]
  obtain ⟨τ,j⟩ := smoothTau hs (show |Y (jacobian u p)| < X (jacobian u p) by linarith)
  obtain ⟨_,a,b⟩ := j.self_of_nhds
  let v := τ p
  let w := (X (jacobian u p))⁻¹ • fderiv ℝ u p v
  have hw : ‖w‖ = 1 := by
    unfold w v;rw [norm_smul,b,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp),inv_mul_cancel₀ xp.ne']
  have f : fderiv ℝ u p v = X (jacobian u p) • w := (smul_inv_smul₀ xp.ne' _).symm
  obtain ⟨I,l,hI,k⟩ := net (Real.sqrt G) (by positivity) v
  obtain ⟨J,r,hJ,m⟩ := net (Real.sqrt G) (by positivity) (-v)
  let F := fun e : Plane => -e
  let T := I ∪ J
  have unit : ∀ e ∈ T, ‖e‖ = 1 := by
    intro e u
    exact (Finset.mem_union.mp u).elim (hI e) (hJ e)
  refine ⟨T.image F,Finset.card_image_le.trans ((Finset.card_union_le I J).trans
    (Nat.add_le_add l r)),?_,?_⟩
  · intro e u
    obtain ⟨y,y₀,rfl⟩ := Finset.mem_image.mp u
    simpa [F] using unit y y₀
  intro x y d
  obtain ⟨q,z,t,exit⟩ := hit x y
  obtain ⟨n,o⟩ := pair8Nonzero ec z
  have h : ∃ e ∈ T, dist e (rayDir x q) ≤ η*Real.sqrt G := by
    rcases twoCaps8 hg hp big pos gap xc a hw f n o t (lip p i x y d) with j|j
    · obtain ⟨e,u,d⟩ := k _ (rayUnit n) j
      exact ⟨e,Finset.mem_union_left _ u,d⟩
    · obtain ⟨e,u,d⟩ := m _ (rayUnit n) j
      exact ⟨e,Finset.mem_union_right _ u,d⟩
  obtain ⟨e,u,b⟩ := h
  refine ⟨F e,Finset.mem_image_of_mem F u,⟨sub y,z.1.1.1.1⟩,?_⟩
  intro j a l
  simpa only [F,smul_neg,sub_eq_add_neg] using exit e (unit e u) b _ ⟨a,l⟩
#print axioms stripCover8
