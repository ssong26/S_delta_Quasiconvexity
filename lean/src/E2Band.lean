import E2Cover
import E2Graph
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 1600000 in
theorem fixedBand8 {u : Plane → Plane} {c : ℝ} (hs : ContDiff ℝ ∞ u)
    (N1 : ∀ p, X (jacobian u p) = c → |Y (jacobian u p)| < c)
    (N2 : ∀ p, X (jacobian u p) = c → 0 < ‖fderiv ℝ (fun x => X (jacobian u x)) p‖)
    {K : Set Plane} (hk : IsClosed K) {e : Plane} {S H : Set Plane}
    (ms : MeasurableSet S) (sub : S ⊆ band8 u c)
    {α : Plane → ℝ} (ma : Measurable α)
    {m η G b R ε : ℝ} (hm : 0 < m) (he : 0 < η)
    (hg : 0 < G) (hb : 0 < b) (hr : 0 < R) (hε : 0 < ε)
    (data : ∀ p ∈ S, 0 < α p ∧
      |⟪levelNormal (fun x => X (jacobian u x)) p,e⟫| ≤ 2*α p)
    (cover : ∀ p ∈ H, ∃ y ∈ S, ∃ x : ℝ, p = y+x • e ∧ |x| ≤ 2*b/(m*α y) ∧
      p ∈ K ∧ ∀ z ∈ Icc (4*ε*R/G) (η*G), p-z • e ∉ K) :
    volume H ≤ ENNReal.ofReal (16*R*(1+4/(m*η))*ε/G) * 2 *
      ∫⁻ p in S, ENNReal.ofReal (α p+b/G) ∂μH[1] := by
  classical
  let f := fun x => X (jacobian u x)
  obtain ⟨n,U,I,a,σ,v,dis,cov⟩ := bandCover8 hs N1 N2
  let B := fun j => S ∩ firstGamma (band8 u c) U j
  let T := fun j => {p ∈ H | ∃ y ∈ B j, ∃ x : ℝ, p = y+x • e ∧ |x| ≤ 2*b/(m*α y)}
  have eq : S = ⋃ j, B j := by
    unfold B;rw [← inter_iUnion,cov,inter_eq_left.mpr sub]
  have dj : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun i j k => (dis k).mono inter_subset_right inter_subset_right
  have mb : ∀ j, MeasurableSet (B j) := fun j => ms.inter (v j).2.2.1
  have ch : H ⊆ ⋃ j, T j := by
    intro p hp
    obtain ⟨y,l,x,q,b,_⟩ := cover p hp
    rw [eq] at l
    obtain ⟨j,m⟩ := mem_iUnion.mp l
    exact mem_iUnion.mpr ⟨j,hp,y,m,x,q,b⟩
  rw [eq,lintegral_iUnion mb dj,← ENNReal.tsum_mul_left]
  refine (measure_mono ch).trans ((measure_iUnion_le T).trans (tsum_le_tsum fun j => ?_))
  obtain ⟨_,op,_,graph,back⟩ := v j
  let w := (I j).piecewise (σ j) (fun _ => (0 : Plane))
  have smooth : ContinuousOn (σ j) (I j) := fun t i => (graph t i).1.continuousAt.continuousWithinAt
  have mw : Measurable w := smooth.measurable_piecewise continuousOn_const op.measurableSet
  let W := I j ∩ w ⁻¹' B j
  have z : MeasurableSet W := op.measurableSet.inter ((mb j).preimage mw)
  refine fixedPatch8 (e := e) mw hk z (i := a j) ma hm he hg hb hr hε ?_ ?_
  · intro t i
    obtain ⟨h,l,b,y⟩ := graph t i.1
    have eqw : w =ᶠ[𝓝 t] σ j := by
      filter_upwards [op.mem_nhds i.1] with x hx;exact piecewise_eq_of_mem _ _ _ hx
    have wt := eqw.eq_of_nhds
    have sw : w t ∈ S := (show w t ∈ B j from i.2).1
    obtain ⟨al,angle⟩ := data _ sw
    refine ⟨i.2,by rw [wt];exact l,(h.differentiableAt (by norm_num)).congr_of_eventuallyEq eqw,
      by rw [eqw.deriv_eq];exact y,al,levelNormal f (w t),?_,?_,angle⟩
    · have pos : 0 < ‖grad f (w t)‖ := by simpa [grad,f] using N2 _ (sub sw).2
      rw [levelNormal,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ pos.ne']
    · have df : DifferentiableAt ℝ f (σ j t) :=
        (levelSmoothTwo hs ((N1 _ b).trans_eq b.symm)).differentiableAt (by norm_num)
      have dc : HasDerivAt (f ∘ σ j) 0 t :=
        (hasDerivAt_const t c).congr_of_eventuallyEq (by
          filter_upwards [op.mem_nhds i.1] with x hx;exact (graph x hx).2.2.1)
      have y := (df.hasFDerivAt.comp_hasDerivAt t
        (h.differentiableAt (by norm_num)).hasDerivAt).unique dc
      rw [wt,eqw.deriv_eq,levelNormal,real_inner_smul_left,ev,der,y,mul_zero]
  · rintro p ⟨hp,y,l,x,q,b⟩
    obtain ⟨m,k⟩ := back y l.2
    have t : w (y (a j)) = y := (piecewise_eq_of_mem _ _ _ m).trans k
    obtain ⟨_,_,_,_,_,h,r⟩ := cover p hp
    exact ⟨_,⟨m,show w (y (a j)) ∈ B j by rw [t];exact l⟩,x,by rw [t];exact q,
      by rw [t];exact b,h,r⟩
#print axioms fixedBand8
