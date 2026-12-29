import E2Sum
import E2Cone
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 1200000 in
theorem classArea8 {u : Plane → Plane} {c : ℝ} (hs : ContDiff ℝ ∞ u)
    (N1 : ∀ p, X (jacobian u p) = c → |Y (jacobian u p)| < c)
    (N2 : ∀ p, X (jacobian u p) = c → 0 < ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    {K : Set Plane} (hk : IsClosed K) {S H : Set Plane}
    (ms : MeasurableSet S) (sub : S ⊆ band8 u c)
    (ac : ContinuousOn (alpha8 u) (band8 u c))
    {m η G b R ε W : ℝ} (hm : 0 < m) (he : 0 < η)
    (hg : 0 < G) (hb : 0 < b) (hr : 0 < R) (hε : 0 < ε)
    {I : Finset Plane} {N : ℕ}
    (count : ∀ p, ∀ J : Finset Plane, J ⊆ I → (∀ e ∈ J, ‖e‖ = 1 ∧ p ∈ cone8 u c W e) → J.card ≤ N)
    (cover : ∀ p ∈ H, ∃ e ∈ I, ‖e‖ = 1 ∧ ∃ y ∈ S, y ∈ cone8 u c W e ∧
      0 < alpha8 u y ∧ |⟪levelNormal (fun x => X (jacobian u x)) y,e⟫| ≤ 2*alpha8 u y ∧
      ∃ x : ℝ, p = y+x • e ∧ |x| ≤ 2*b/(m*alpha8 u y) ∧
      p ∈ K ∧ ∀ z ∈ Icc (4*ε*R/G) (η*G), p-z • e ∉ K) :
    volume H ≤ ENNReal.ofReal (16*R*(1+4/(m*η))*ε/G) * 2 * N *
      ∫⁻ p in S, ENNReal.ofReal (alpha8 u p+b/G) ∂μH[1] := by
  classical
  let n := levelNormal (fun x => X (jacobian u x))
  have cl : IsClosed (band8 u c) := isClosed_closedBall.inter
    (isClosed_eq (Xc.comp (jacSmooth (hs.of_le (by simp)))) continuous_const)
  let α := (band8 u c).piecewise (alpha8 u) (fun _ => (0:ℝ))
  let ν := (band8 u c).piecewise n (fun _ => (0:Plane))
  have ma : Measurable α := ac.measurable_piecewise continuousOn_const cl.measurableSet
  have mn : Measurable ν := (normalOn8 hs N1 N2).measurable_piecewise continuousOn_const cl.measurableSet
  let F := fun e => {y ∈ cone8 u c W e | ‖e‖ = 1 ∧ 0 < α y ∧ |⟪ν y,e⟫| ≤ 2*α y}
  have me (e) : MeasurableSet (F e) := (coneClosed8 hs c W e).measurableSet.inter
    ((show MeasurableSet {x : Plane | ‖e‖ = 1} by by_cases q : ‖e‖ = 1 <;> simp [q]).inter
      ((measurableSet_lt (measurable_const (a := (0:ℝ))) ma).inter
      (measurableSet_le ((show Continuous (fun v : Plane => |⟪v,e⟫|) by fun_prop).measurable.comp mn) (show Measurable (fun x => 2*α x) by fun_prop))))
  let V := fun e => {p : Plane | ∃ y ∈ F e ∩ S, ∃ x : ℝ, p = y+x • e ∧ |x| ≤ 2*b/(m*α y) ∧
      p ∈ K ∧ ∀ z ∈ Icc (4*ε*R/G) (η*G), p-z • e ∉ K}
  have j : H ⊆ ⋃ e ∈ I, V e := by
    intro p i
    obtain ⟨e,l,un,y,s,v,a,d,x,b,w,h,t⟩ := cover p i
    have eq : α y = alpha8 u y := piecewise_eq_of_mem _ _ _ (sub s)
    have eq' : ν y = n y := piecewise_eq_of_mem _ _ _ (sub s)
    refine mem_iUnion₂.mpr ⟨e,l,y,⟨⟨v,un,by rwa [eq],by rw [eq,eq'];exact d⟩,s⟩,x,b,?_,h,t⟩
    rwa [eq]
  let g := fun p => ENNReal.ofReal (α p+b/G)
  have mg : Measurable g := by unfold g;fun_prop
  have eq : (∫⁻ p in S, ENNReal.ofReal (alpha8 u p+b/G) ∂μH[1]) = ∫⁻ p in S, g p ∂μH[1] := by
    apply setLIntegral_congr_fun ms
    intro p i
    simp [g,α,sub i]
  rw [eq]
  apply sumDirections8 (S := F) j (fun e _ => me e) mg
  · exact fun p J t h => count p J t (fun e l => ⟨(h e l).2.1,(h e l).1⟩)
  · intro e i
    apply fixedBand8 hs N1 N2 hk (e := e) ((me e).inter ms) (inter_subset_right.trans sub)
      ma hm he hg hb hr hε _ (fun _ l => l)
    intro p l
    have t := l.1.2.2
    have eq' : ν p = n p := piecewise_eq_of_mem _ _ _ (sub l.2)
    rw [eq'] at t
    exact t
#print axioms classArea8
