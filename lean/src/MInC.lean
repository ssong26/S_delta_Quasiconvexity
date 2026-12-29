import MInB
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

theorem Deep.split {Q θ d : ℝ} {s p q x : Plane} (h : Deep u c P₀ L Q θ s p q d x) (n : p ≠ q)
    (l : d < dist p q) : x-q = dist x q • rayDir p q ∧ dist x q = dist p q-d := by
  have split : x-q = (dist p q-d) • rayDir p q := by
    rw [sub_smul,rayScale]
    nth_rewrite 1 [show x = p-d • rayDir p q from eq_sub_of_add_eq h.eq.symm]
    abel
  have dxq : dist x q = dist p q-d := by
    rw [dist_eq_norm,split,norm_smul,rayUnit n,mul_one,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr l)]
  exact ⟨by rw [dxq];exact split,dxq⟩

set_option maxHeartbeats 1500000 in
theorem Inward.secondNone (h : Inward u K S c γ P P₀ L) {κ a ξ : ℝ} (hκ : 0 < κ) (ha : 0 < a) (R : ℝ)
    (hx : 0 < ξ) (hx' : ξ < 1/2) :
    ∃ b > (0:ℝ), ∀ ε > (0:ℝ), ∀ s p q, (s,p,q) ∈ thickPairs u K P c γ a R →
      pairError u c (s,p,q) < b → 0 < c-X (jacobian u p) → κ*dist p s ≤ c-X (jacobian u p) →
      p ∈ cutA u K c ξ ε → q ∈ cutA u K c ξ ε → ε*dist p q ≤ slack u c p q := by
  have C := h.crv
  have cp := C.cp
  have PS := h.PP.trans h.P₀S
  obtain ⟨Q,hQ,dp⟩ := h.deep hκ ha R
  obtain ⟨B,bB⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp C.k.isBounded
  obtain ⟨kT,gT,m₀,hm₀,nT⟩ := C.big (B+Q)
  obtain ⟨m,hm,sl⟩ := C.slope
  obtain ⟨M,hM,nb⟩ := C.normBound
  obtain ⟨δ,hd,A,hA,G,hG,ex⟩ := secondExclude C.hs kT gT cp hm₀
  let lam := m/M
  have hl : 0 < lam := by positivity
  let θ' := ξ*m/16
  have ht' : 0 < θ' := by positivity
  obtain ⟨δ₁,hd₁,cv⟩ := C.curv ht'
  obtain ⟨δ₂,hd₂,pu⟩ := C.psiUnif ht'
  obtain ⟨δ₃,hd₃,lu⟩ := h.lenUnif (show 0 < ξ*a/16 by positivity)
  let ζ := min (δ₁/2) (ξ*m*a/(64*(c+1)*(1+ξ*m*a)))
  have hζ : 0 < ζ := by positivity
  obtain ⟨δ₄,hd₄,tu⟩ := C.tauUnif hζ
  let E₁ := 1/lam+A*(Q+1)/(lam*m₀)
  have h1 : 0 < E₁ := by positivity
  let θ := min (min (1/2) (ζ/4)) (min (min (ξ*a/64) (ξ/(8*E₁))) (min (min (ξ*m/(16*(G+c/a))) (δ/(2*(Q+2))))
    (min (δ₁/4) (min δ₂ (min δ₃ δ₄)/(2*(Q+1))))))
  have hθ : 0 < θ := by positivity
  have t1 : θ ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : θ ≤ ζ/4 := (min_le_left _ _).trans (min_le_right _ _)
  have r1 : θ ≤ _ := min_le_right _ _
  have t3 : θ ≤ ξ*a/64 := r1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t4 : θ ≤ ξ/(8*E₁) := r1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r2 : θ ≤ _ := r1.trans (min_le_right _ _)
  have t5 : θ ≤ ξ*m/(16*(G+c/a)) := r2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t6 : θ ≤ δ/(2*(Q+2)) := r2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : θ ≤ _ := r2.trans (min_le_right _ _)
  have t7 : θ ≤ δ₁/4 := r3.trans (min_le_left _ _)
  have t8 : θ ≤ min δ₂ (min δ₃ δ₄)/(2*(Q+1)) := r3.trans (min_le_right _ _)
  have t3' : ξ*a/64 ≤ a/128 := by nlinarith only [ha,hx']
  obtain ⟨b,hb,main⟩ := dp θ hθ
  refine ⟨b,hb,?_⟩
  intro ε he s p q mz ez gp lo pa qa
  by_contra! sm
  obtain ⟨d,x,D⟩ := main s p q mz ez gp lo
  have ms := mz.1
  have aq : a ≤ dist p q := mz.2.2.2.1
  have ne : p ≠ q := dist_pos.mp (ha.trans_le aq)
  have ne' : u p ≠ u q := dist_pos.mp (ha.trans_le mz.2.2.2.2.1)
  have dpos := D.hd
  have dθ := D.dθ
  obtain ⟨sp,dxq⟩ := D.split ne (by linarith)
  obtain ⟨y,my,z,mz',dy,dz,oy,oz⟩ := D.two
  have θd : θ*d ≤ d/2 := by nlinarith only [t1,dpos]
  have θ0 : 0 ≤ θ*d := by positivity
  have Qd0 : 0 ≤ Q*d := by positivity
  have qθ : Q*d ≤ Q*θ := mul_le_mul_of_nonneg_left dθ hQ.le
  have dyθ : dist y x ≤ θ := by linarith
  have ys : dist y s < min δ₂ (min δ₃ δ₄) := by
    have w := dist_triangle y x s
    have dx := D.dx
    rw [le_div_iff₀ (by positivity)] at t8
    have : 0 < min δ₂ (min δ₃ δ₄) := by positivity
    linarith
  have ySm := h.P₀S my
  have ψs := sl s (PS ms)
  have y1 := pu s (PS ms) y ySm (ys.trans_le (min_le_left _ _))
  have y2 := lu s (h.PP ms) y my (ys.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have y3 := tu s (PS ms) y ySm (ys.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨q₁,mq₁,n₁,s₁,l₁,tt₁,L₁⟩ := h.far y my
  obtain ⟨e₁,sat⟩ := C.inDir ySm n₁ s₁ l₁ tt₁
  have n₁' : u y ≠ u q₁ := dist_pos.mp ((mul_pos cp (dist_pos.mpr n₁)).trans_eq (sub_eq_zero.mp s₁))
  have b₁ : rayDir (u y) (u q₁) = tauImg u c y := by
    unfold tauImg;rw [← e₁,sat,smul_smul,inv_mul_cancel₀ cp.ne',one_smul]
  let w := d⁻¹ • (p-y)
  have pw : p = y+d • w := by unfold w;rw [smul_inv_smul₀ dpos.ne'];abel
  have wt : dist w (rayDir p q) ≤ θ := by
    have e : w-rayDir p q = d⁻¹ • (x-y) := by
      unfold w
      have := D.eq
      rw [show p-y = (x-y)+d • rayDir p q by nth_rewrite 1 [this];abel,smul_add,inv_smul_smul₀ dpos.ne']
      abel
    rw [dist_eq_norm,e,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos dpos,← dist_eq_norm,dist_comm,
      inv_mul_le_iff₀ dpos]
    linarith
  have wτ : dist w (tauOut u y) < 2*ζ := by
    have a1 := dist_triangle w (rayDir p q) (tauOut u y)
    have a2 := dist_triangle (rayDir p q) (tauOut u s) (tauOut u y)
    rw [dist_comm (tauOut u s)] at a2
    linarith [D.dir]
  have ζ1 : ζ ≤ δ₁/2 := min_le_left _ _
  have nw : ‖w‖ ≤ 2 := by
    have := norm_add_le (w-rayDir p q) (rayDir p q)
    rw [sub_add_cancel,rayUnit ne,← dist_eq_norm] at this
    linarith
  have curv : ∀ r ∈ Ioo (0:ℝ) d, -(psiOut u s+2*θ') ≤ ⟪rayDir (u y) (u q₁),bend u (y+r • w) w⟫ := by
    rintro r ⟨r0,r1⟩
    rw [b₁]
    have := cv y ySm (y+r • w) w (by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos r0]
      nlinarith only [norm_nonneg w,nw,r0,r1,dθ,t7,hd₁]) (wτ.trans_le (by linarith))
    linarith [(abs_lt.mp y1).2]
  have sB : ‖s‖ ≤ B := mem_closedBall_zero_iff.mp (bB (PS ms))
  have sT : s ∈ closedBall (0:Plane) (B+Q) ∩ {x | X (jacobian u x) = c} :=
    ⟨mem_closedBall_zero_iff.mpr (by linarith),C.lev s (PS ms)⟩
  have xT : x ∈ closedBall (0:Plane) (B+Q) ∩ {x | X (jacobian u x) = c} := by
    refine ⟨mem_closedBall.mpr ?_,D.lev⟩
    have := dist_triangle x s 0
    rw [dist_zero_right s] at this
    have := D.dx
    have : Q*θ ≤ Q := by nlinarith only [hQ,t1]
    linarith
  have lamψ : lam*‖fderiv ℝ F[u] s‖ ≤ psiOut u s := by
    refine le_trans ?_ ψs
    calc lam*‖fderiv ℝ F[u] s‖ ≤ lam*M := by gcongr;exact nb s (PS ms)
      _ = m := by unfold lam;field_simp
  have pψ : 0 < psiOut u s := hm.trans_le ψs
  have ψs' : m ≤ psiOut u s := ψs
  have dd : (Q+2)*d ≤ δ/2 := by
    have := dθ.trans t6
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have Ly : dist y q₁ = L y := L₁
  have Lyb := (abs_lt.mp y2).1
  have ln := D.len
  have py : dist p y ≤ 2*d := by
    rw [pw,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos dpos]
    nlinarith only [nw,dpos]
  have pq₁ := dist_triangle y p q₁
  rw [dist_comm y p] at pq₁
  have ub := ex K p q s x y z y q₁ (rayDir p q) (tauOut u s) w ξ ε d (θ*d) (psiOut u s) lam (psiOut u s+2*θ')
    he hx dpos hl pa qa mq₁ sT xT D.lev (nT x xT) (nT s sT) (by linarith) (by linarith [D.dx])
    D.eq (rayUnit ne) (dist_pos.mp (by rw [dxq];linarith)) sp ne' rfl lamψ oy.le oz.le (by
      rintro w (rfl|rfl)
      · exact ⟨C.lev _ (h.P₀S my),dy,h.P₀K my⟩
      · exact ⟨C.lev _ (h.P₀S mz'),dz,h.P₀K mz'⟩)
    n₁ (C.lev y ySm).le s₁ pw sat curv a ha aq hx' (by linarith) (by linarith)
  refine absurd (ub ?_ ?_ ?_ ?_ ?_) (not_lt.mpr sm.le)
  · have := D.dep
    have z : 0 ≤ psiOut u s*d^2 := by positivity
    have z' := mul_le_mul_of_nonneg_right t1 z
    linarith
  · have b1 : a ≤ 2*dist x q := by rw [dxq];linarith
    have e5 : (G+c/a)*θ ≤ ξ*m/16 := by
      rw [le_div_iff₀ (by positivity)] at t5;linarith
    calc _ ≤ (G+c/a)*(θ*d)^2 := by gcongr
      _ = (G+c/a)*θ*θ*d^2 := by ring
      _ ≤ ξ*m/16*1*d^2 := by gcongr;linarith
      _ ≤ ξ*psiOut u s/16*1*d^2 := by gcongr
      _ = _ := by ring
  · have : ξ*m ≤ ξ*psiOut u s := by gcongr
    unfold θ';linarith
  · have a2 : dist x s+d ≤ (Q+1)*θ := by linarith [D.dx]
    calc _ ≤ θ/lam+A*((Q+1)*θ)/(lam*m₀) := by gcongr;exact D.dir.le
      _ = E₁*θ := by unfold E₁;field_simp
      _ ≤ E₁*(ξ/(8*E₁)) := by gcongr
      _ = _ := by field_simp
  · rw [e₁]
    have o2 : ζ ≤ ξ*m*a/(64*(c+1)*(1+ξ*m*a)) := min_le_right _ _
    have pp : 0 < ξ*m*a := by positivity
    have o3 : 64*(c+1)*ζ ≤ ξ*m*a/(1+ξ*m*a) := by
      rw [le_div_iff₀ (by positivity)] at o2 ⊢
      linarith
    have o4 : ξ*m*a/(1+ξ*m*a) ≤ ξ*m*a := div_le_self pp.le (by linarith)
    have o5 : ξ*m*a/(1+ξ*m*a) ≤ 1 := by rw [div_le_one (by positivity)];linarith
    have o6 : ζ ≤ 1 := by nlinarith only [o3,o5,hζ,cp]
    have o7 : dist w (tauOut u y)^2 ≤ 4*ζ := by nlinarith only [dist_nonneg (x := w) (y := tauOut u y),wτ,hζ,o6]
    have o8 : a/2 ≤ dist y q₁+d := by rw [Ly];linarith
    have o9 : ξ*m*(a/2) ≤ ξ*psiOut u s*(dist y q₁+d) := by gcongr
    have o10 := mul_le_mul_of_nonneg_left o7 cp.le
    linarith
#print axioms Inward.secondNone
