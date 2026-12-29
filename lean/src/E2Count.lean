import E2Turn
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

def cone8 (u : Plane → Plane) (c W : ℝ) (e : Plane) :=
  {s ∈ band8 u c | ∃ v : Plane, ‖v‖ = 1 ∧ ‖fderiv ℝ u s v‖ = c ∧ dist e v ≤ W}

theorem coneClosed8 {u : Plane → Plane} (hs : ContDiff ℝ ∞ u) (c W : ℝ) (e : Plane) :
    IsClosed (cone8 u c W e) := by
  have k : IsCompact (band8 u c) := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (Xc.comp (jacSmooth (hs.of_le (by simp)))) continuous_const)
  let T := (band8 u c ×ˢ sphere (0:Plane) 1) ∩
    {z : Plane × Plane | ‖fderiv ℝ u z.1 z.2‖ = c ∧ dist e z.2 ≤ W}
  have j := hs.continuous_fderiv (by simp)
  have t : IsCompact T := (k.prod (isCompact_sphere (0:Plane) 1)).inter_right
    ((isClosed_eq (show Continuous (fun z : Plane × Plane => ‖fderiv ℝ u z.1 z.2‖) by fun_prop)
      (continuous_const (y := c))).inter (isClosed_le (show Continuous (fun z : Plane × Plane => dist e z.2) by fun_prop) (continuous_const (y := W))))
  have eq : cone8 u c W e = Prod.fst '' T := by
    ext s
    constructor
    · rintro ⟨a,v,b,l,h⟩
      exact ⟨(s,v),⟨⟨a,mem_sphere_zero_iff_norm.mpr b⟩,l,h⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨⟨a,b⟩,l,h⟩,rfl⟩
      exact ⟨a,y,mem_sphere_zero_iff_norm.mp b,l,h⟩
  exact eq.symm ▸ (t.image continuous_fst).isClosed

theorem coneCount8 (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ {u : Plane → Plane} {c : ℝ}, 0 < c →
      (∀ p, X (jacobian u p) = c → |Y (jacobian u p)| < c) →
      ∀ R > (0:ℝ), ∀ I : Finset Plane,
      (∀ e ∈ I, ‖e‖ = 1) →
      (↑I : Set Plane).PairwiseDisjoint (fun e => closedBall e (η*R/2)) →
      ∀ p, (∀ e ∈ I, p ∈ cone8 u c (B*R) e) → I.card ≤ N := by
  classical
  obtain ⟨N,h⟩ := directionNet8 B (half_pos hη)
  refine ⟨N+N,?_⟩
  intro u c hc gap R hr I unit dis p mem
  rcases I.eq_empty_or_nonempty with a|⟨e,j⟩
  · simp [a]
  obtain ⟨m,v,b,l,_⟩ := mem e j
  obtain ⟨J,a,_,w⟩ := h R hr v
  obtain ⟨J',a',_,w'⟩ := h R hr (-v)
  have sel : ∀ x ∈ I, ∃ y ∈ J ∪ J', y ∈ closedBall x (η*R/2) := by
    intro x i
    obtain ⟨_,t,k,r,d⟩ := mem x i
    rcases topUnique hc m.2 (gap p m.2) b k l r with q|q
    · obtain ⟨y,u,z⟩ := w x (unit x i) (q ▸ d)
      exact ⟨y,Finset.mem_union_left _ u,mem_closedBall.mpr (by linarith)⟩
    · obtain ⟨y,u,z⟩ := w' x (unit x i) (q ▸ d)
      exact ⟨y,Finset.mem_union_right _ u,mem_closedBall.mpr (by linarith)⟩
  choose! f g b using sel
  refine (Finset.card_le_card_of_injOn f g ?_).trans ((Finset.card_union_le J J').trans (Nat.add_le_add a a'))
  intro x i y j l
  by_contra n
  exact disjoint_left.mp (dis i j n) (b x i) (l.symm ▸ b y j)
#print axioms coneClosed8
#print axioms coneCount8
