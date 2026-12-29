import ECross
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
open Filter Topology Set
noncomputable section
namespace Morrey
def isTight (v : Plane → Plane) (c : ℝ) (S : Set Plane) :=
  ∀ x ∈ S, ∀ y ∈ S, deficit v c x y = 0
def blocks (v : Plane → Plane) (c : ℝ) :=
  {S : Set Plane | Maximal (isTight v c) S ∧ (interior S).Nonempty}
variable {v : Plane → Plane} {c : ℝ} {S T : Set Plane}

theorem tightMax (a : isTight v c S) : ∃ T, S ⊆ T ∧ Maximal (isTight v c) T := by
  let R := {U | isTight v c U}
  have chains : ∀ C ⊆ R, IsChain (· ⊆ ·) C → C.Nonempty → ∃ U ∈ R, ∀ W ∈ C, W ⊆ U := by
    intro C hC chain _
    refine ⟨⋃₀ C,?_,fun W hW => subset_sUnion_of_mem hW⟩
    intro x hx y hy
    obtain ⟨U,hU,b⟩ := mem_sUnion.mp hx
    obtain ⟨V,hV,d⟩ := mem_sUnion.mp hy
    obtain ⟨W,hW,l,r⟩ := chain.directedOn U hU V hV
    exact hC hW _ (l b) _ (r d)
  exact zorn_subset_nonempty R chains S a

theorem tightFull (h : Maximal (isTight v c) S) (x : Plane)
    (a : ∀ q ∈ S, deficit v c x q = 0) : x ∈ S := by
  have l : isTight v c (insert x S) := by
    rintro y (rfl|m) z (rfl|n)
    · simp [deficit]
    · exact a _ n
    · exact (deficitSym _ _).trans (a _ m)
    · exact h.prop _ m _ n
  rw [h.eq_of_subset l (subset_insert _ _)]
  exact mem_insert _ _

theorem tightConvex (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c)
    (h : Maximal (isTight v c) S) : Convex ℝ S := by
  intro x m y n a b ha hb e
  apply tightFull h
  intro q l
  rw [deficitMix hv hc (h.prop _ m _ n) ha hb e,h.prop _ m _ l,h.prop _ n _ l]
  ring

theorem tightClosed (hv : Continuous v) (h : Maximal (isTight v c) S) : IsClosed S := by
  have e : S = {p | ∀ q ∈ S, deficit v c p q = 0} := Set.ext fun x => ⟨h.prop x,tightFull h x⟩
  conv => arg 1;rw [e]
  simp only [ofPred_forall]
  refine isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  unfold deficit
  fun_prop

theorem tightOverlap (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c)
    (m : Maximal (isTight v c) S) (n : Maximal (isTight v c) T)
    {z : Plane} (s : z ∈ S) (t : z ∈ interior T) : S = T := by
  apply m.eq_of_subset n.prop
  intro x hx
  apply tightFull n
  intro y hy
  have l : Continuous (fun a : ℝ => (1-a) • z + a • x) := by fun_prop
  have e : ∀ᶠ a in 𝓝[>] (0:ℝ), (1-a) • z + a • x ∈ T :=
    l.continuousWithinAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using t))
  obtain ⟨a,w,p,b⟩ := (e.and ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  have d := n.prop _ w _ hy
  rw [deficitMix hv hc (m.prop _ s _ hx) (sub_nonneg.mpr b.le) p.le (by ring),
    n.prop _ (interior_subset t) _ hy,mul_zero,zero_add] at d
  exact (mul_eq_zero.mp d).resolve_left p.ne'

theorem blocksCountable (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c) :
    (blocks v c).Countable := by
  have h : (blocks v c).PairwiseDisjoint interior := by
    intro S s T t ne
    exact disjoint_left.mpr fun _ m n => ne (tightOverlap hv hc s.1 t.1 (interior_subset m) n)
  exact h.countable_of_isOpen (fun _ _ => isOpen_interior) (fun _ m => m.2)

theorem crossingBlock (hv : LipschitzWith c.toNNReal v) (hc : 0 ≤ c)
    {x y p q z : Plane} (a : deficit v c x y = 0) (b : deficit v c p q = 0)
    (m : z ∈ openSegment ℝ x y) (n : z ∈ segment ℝ p q)
    (span : affineSpan ℝ (segment ℝ x y ∪ segment ℝ p q) = ⊤) :
    ∃ T ∈ blocks v c, segment ℝ x y ∪ segment ℝ p q ⊆ T := by
  have e := (lemma9 hv hc a b m n).1
  have h : isTight v c (convexHull ℝ (segment ℝ x y ∪ segment ℝ p q)) := by
    intro i hi j hj
    unfold deficit
    rw [e i hi j hj,mul_pow,sub_self]
  obtain ⟨T,l,r⟩ := tightMax h
  have sub := (subset_convexHull ℝ _).trans l
  exact ⟨T,⟨r,(tightConvex hv hc r).interior_nonempty_iff_affineSpan_eq_top.mpr
    (top_unique (span.ge.trans (affineSpan_mono ℝ sub)))⟩,sub⟩
#print axioms tightMax
#print axioms tightFull
#print axioms tightConvex
#print axioms tightClosed
#print axioms tightOverlap
#print axioms blocksCountable
#print axioms crossingBlock
