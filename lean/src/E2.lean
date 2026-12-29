import ELeft
open Filter Topology Set MeasureTheory
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {A : Mat} {k : NNReal} {c : ℝ}
def slack (u : Plane → Plane) (c : ℝ) (p q : Plane) := c*dist p q-dist (u p) (u q)
theorem enlarge (hu : Continuous u) (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c)
    {K} (hk : allowed u c K) :
    ∃ L, K ⊆ L ∧ allowed u c L ∧ ∀ p, (∀ q ∈ L, 0 ≤ slack u c p q) → p ∈ L := by
  let S := {L : Set Plane | PerSet L ∧ ∀ x ∈ L, ∀ y ∈ L, 0 ≤ slack u c x y}
  have chains : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ L ∈ S, ∀ U ∈ C, U ⊆ L := by
    intro C hC chain _
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun U hU => subset_sUnion_of_mem hU⟩
    · intro x hx n
      obtain ⟨U,hU,h⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨U,hU,(hC hU).1 x h n⟩
    · intro x hx y hy
      obtain ⟨U,hU,a⟩ := mem_sUnion.mp hx
      obtain ⟨V,hV,b⟩ := mem_sUnion.mp hy
      obtain ⟨W,hW,l,r⟩ := chain.directedOn U hU V hV
      exact (hC hW).2 x (l a) y (r b)
  have ce := Real.coe_toNNReal c (by linarith)
  have hK : K ∈ S := by
    refine ⟨hk.2.1,fun x hx y hy => sub_nonneg.mpr ?_⟩
    simpa only [ce] using hk.2.2.dist_le_mul x hx y hy
  obtain ⟨L,sub,m⟩ := zorn_subset_nonempty S chains K hK
  have l : L ∈ S := m.prop
  have full (p) (h : ∀ q ∈ L, 0 ≤ slack u c p q) : p ∈ L := by
    let O := range (fun n => p + shift n)
    have cross (x) (hx : x ∈ L) (n : Z) : 0 ≤ slack u c (p + shift n) x := by
      have a := h _ (l.1 _ hx (-n))
      have e : x + shift (-n) + shift n = x := by ext i;simp [shift]
      unfold slack
      rw [← e]
      rw [hp,hp,dist_add_right,dist_add_right]
      exact a
    have ho : L ∪ O ∈ S := by
      constructor
      · rintro x (hx|⟨n,rfl⟩) t
        · exact Or.inl (l.1 _ hx t)
        · exact Or.inr ⟨n+t,by dsimp;rw [shiftAdd,add_assoc]⟩
      · rintro x (hx|⟨n,rfl⟩) y (hy|⟨t,rfl⟩)
        · exact l.2 x hx y hy
        · simpa only [slack,dist_comm] using cross x hx t
        · exact cross _ hy n
        · unfold slack
          rw [hp,hp,dist_add_left,dist_add_left,dist_eq_norm,dist_eq_norm,← map_sub]
          exact sub_nonneg.mpr ((spectral A c (by linarith)).mpr (ha.trans hc.le) _)
    rw [m.eq_of_subset (t := L ∪ O) ho subset_union_left]
    exact Or.inr ⟨0,by ext i;simp [shift]⟩
  refine ⟨L,sub,⟨?_,l.1,LipschitzOnWith.of_dist_le_mul ?_⟩,full⟩
  · have e : L = {p | ∀ q ∈ L, 0 ≤ slack u c p q} :=
      Set.ext fun p => ⟨l.2 p,full p⟩
    conv => arg 1;rw [e]
    simp only [ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_le continuous_const
      ((continuous_const.mul (continuous_id.dist continuous_const)).sub (hu.dist continuous_const))
  · intro x hx y hy
    rw [ce];exact sub_nonneg.mp (l.2 _ hx _ hy)

theorem lemma6 (hu : LipschitzWith k u) (ha : X A ≤ 1) (hp : AffPer A u) (hc : 1 < c) :
    ∃ L, allowed u c L ∧ score u c L = bestH u c ∧
      ∀ p, (∀ q ∈ L, 0 ≤ slack u c p q) → p ∈ L := by
  obtain ⟨K,hk,e⟩ := attainH hu ha hp hc
  obtain ⟨L,s,l,f⟩ := enlarge hu.continuous ha hp hc hk
  refine ⟨L,l,le_antisymm (le_csSup (scoreBound hu c) ⟨_,l,rfl⟩) ?_,f⟩
  rw [← e,← payEq hk,← payEq l]
  apply integral_mono_ae (payI hu hk) (payI hu l)
  filter_upwards [onK hu ha hp hc l] with x hx
  unfold payoff
  by_cases a : x ∈ L
  · rw [indicator_of_notMem (notMem_compl_iff.mpr a)]
    by_cases b : x ∈ K
    · rw [indicator_of_notMem (notMem_compl_iff.mpr b)]
    rw [indicator_of_mem (mem_compl b),gcEq,cost]
    have h := hx a
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    unfold X at h
    unfold Y
    linarith [(nn (jacobian u x)).1]
  rw [indicator_of_mem (mem_compl a),indicator_of_mem (mem_compl (mt (@s x) a))]
#print axioms enlarge
#print axioms lemma6


