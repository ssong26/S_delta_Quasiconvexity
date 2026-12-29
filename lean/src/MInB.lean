import MInA
import LBudget
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

theorem Curve.curv (h : Curve u K S c) {θ : ℝ} (ht : 0 < θ) :
    ∃ δ > (0:ℝ), ∀ σ ∈ S, ∀ x w : Plane, dist x σ < δ → dist w (tauOut u σ) < δ →
      -(psiOut u σ+θ) ≤ ⟪tauImg u c σ,bend u x w⟫ := by
  have cp := h.cp
  let e := fun σ => (tauImg u c σ,σ,tauOut u σ)
  let Z := e '' S
  have kZ : IsCompact Z := h.k.image_of_continuousOn (h.imgCont.prodMk (continuousOn_id.prodMk h.tauCont))
  let G := fun z : Plane × Plane × Plane => ⟪z.1,bend u z.2.1 z.2.2⟫
  have cG : Continuous G := by
    have h2 : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.mp h.hs).2
    have h3 : Continuous (fderiv ℝ (fderiv ℝ u)) := h2.continuous_fderiv (by simp)
    unfold G bend;fun_prop
  have un := kZ.uniformContinuousAt_of_continuousAt G (fun z _ => cG.continuousAt) (Metric.dist_mem_uniformity ht)
  obtain ⟨δ,hd,q⟩ := Metric.mem_uniformity_dist.mp un
  refine ⟨δ,hd,?_⟩
  intro σ m x w dx dw
  have a := q (a := e σ) (b := (tauImg u c σ,x,w)) (by
    simp only [e,Prod.dist_eq,dist_self]
    rw [dist_comm σ,dist_comm (tauOut u σ)]
    exact max_lt hd (max_lt dx dw)) ⟨σ,m,rfl⟩
  have b : G (e σ) = -psiOut u σ := by
    have := levelBend h.hs (h.gap' σ m) (h.tauSpec m).1 (h.imgUnit m) (by
      unfold tauImg;rw [smul_smul,h.lev σ m,mul_inv_cancel₀ cp.ne',one_smul])
    unfold psiOut G e;rw [neg_neg];exact this.symm
  change dist (G (e σ)) (G _) < θ at a
  rw [b,Real.dist_eq,abs_lt] at a
  change -(psiOut u σ+θ) ≤ G (tauImg u c σ,x,w)
  linarith [a.2]

theorem Curve.psiUnif (h : Curve u K S c) {η : ℝ} (he : 0 < η) :
    ∃ δ > (0:ℝ), ∀ s ∈ S, ∀ x ∈ S, dist x s < δ → |psiOut u x-psiOut u s| < η := by
  have := h.k.uniformContinuousOn_of_continuous h.psiCont
  obtain ⟨δ,hd,b⟩ := Metric.uniformContinuousOn_iff.mp this η he
  exact ⟨δ,hd,fun s m x l d => b x l s m d⟩

theorem Inward.lenUnif (h : Inward u K S c γ P P₀ L) {η : ℝ} (he : 0 < η) :
    ∃ δ > (0:ℝ), ∀ s ∈ P₀, ∀ x ∈ P₀, dist x s < δ → |L x-L s| < η := by
  have := h.k₀.uniformContinuousOn_of_continuous h.cL
  obtain ⟨δ,hd,b⟩ := Metric.uniformContinuousOn_iff.mp this η he
  exact ⟨δ,hd,fun s m x l d => b x l s m d⟩

/-- a released pair near `P`: `p = x + d t`, `t` its own direction, `x` on the curve -/
structure Deep (u : Plane → Plane) (c : ℝ) (P₀ : Set Plane) (L : Plane → ℝ) (Q θ : ℝ)
    (s p q : Plane) (d : ℝ) (x : Plane) : Prop where
  hd : 0 < d
  dθ : d ≤ θ
  eq : p = x+d • rayDir p q
  lev : X (jacobian u x) = c
  dx : dist x s ≤ Q*d
  gp : c-X (jacobian u p) ≤ Q*d
  two : ∃ y ∈ P₀, ∃ z ∈ P₀, dist y x ≤ θ*d ∧ dist z x ≤ θ*d ∧
          areaSign 0 (levelNormal F[u] x) (y-x) < 0 ∧ 0 < areaSign 0 (levelNormal F[u] x) (z-x)
  dir : dist (rayDir p q) (tauOut u s) < θ
  img : dist (rayDir (u p) (u q)) (tauImg u c s) < θ
  len : dist p q ≤ L s+θ
  dep : (1-θ)*psiOut u s*d^2/2 ≤ slack u c p q

set_option maxHeartbeats 3000000 in
theorem Inward.deep (h : Inward u K S c γ P P₀ L) {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (R : ℝ) :
    ∃ Q > (0:ℝ), ∀ θ > (0:ℝ), ∃ b > (0:ℝ), ∀ s p q, (s,p,q) ∈ thickPairs u K P c γ a R →
      pairError u c (s,p,q) < b → 0 < c-X (jacobian u p) → κ*dist p s ≤ c-X (jacobian u p) →
      ∃ d x, Deep u c P₀ L Q θ s p q d x := by
  have C := h.crv
  have PS := h.PP.trans h.P₀S
  obtain ⟨Q,hQ,ft⟩ := h.foot hκ
  refine ⟨Q,hQ,?_⟩
  obtain ⟨B,bB⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp C.k.isBounded
  obtain ⟨kT,gT,m₀,hm₀,nT⟩ := C.big (B+Q)
  obtain ⟨m,hm,sl⟩ := C.slope
  obtain ⟨M,hM,nb⟩ := C.normBound
  obtain ⟨δ,hd,A,hA,G,hG,dep⟩ := inwardDepth C.hs kT gT C.cp hm₀
  intro θ₀ hθ₀
  -- small parameter
  let lam := m/M
  have hl : 0 < lam := by positivity
  let E₁ := 1/lam+A*(Q+1)/(lam*m₀)
  let E₂ := 2*(G+c/a)/m
  have h1 : 0 < E₁ := by positivity
  have h2 : 0 < E₂ := by have := C.cp;positivity
  let θ := min θ₀ (min 1 (min (min (θ₀/(2*E₁)) (θ₀/(2*E₂))) (min (δ/(2*(Q+2))) (a/2))))
  have hθ : 0 < θ := by positivity
  have t0 : θ ≤ θ₀ := min_le_left _ _
  have t1 : θ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have t2 : θ ≤ θ₀/(2*E₁) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have t3 : θ ≤ θ₀/(2*E₂) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have t4 : θ ≤ δ/(2*(Q+2)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have t5 : θ ≤ a/2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨b₁,hb₁,f1⟩ := ft θ hθ
  obtain ⟨b₂,hb₂,f2⟩ := h.close ha R (lt_min hθ hb₁)
  refine ⟨min b₁ b₂,lt_min hb₁ hb₂,?_⟩
  intro s p q mz ez gp lo
  have ms := mz.1
  obtain ⟨n1,n2,n3⟩ := f2 _ mz (ez.trans_le (min_le_right _ _))
  simp only at n1 n2 n3
  have aq : a ≤ dist p q := mz.2.2.2.1
  have ne : p ≠ q := dist_pos.mp (ha.trans_le aq)
  have ne' : u p ≠ u q := dist_pos.mp (ha.trans_le mz.2.2.2.2.1)
  have ps : dist p s < b₁ := by
    refine lt_of_le_of_lt ?_ (ez.trans_le (min_le_left _ _))
    exact le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨d,dpos,x,dθ,eq,lx,dx,gq,y,my,z,mz',dy,dz,oy,oz⟩ :=
    f1 s ms p (rayDir p q) ps (rayUnit ne) (n1.trans_le (min_le_right _ _)) gp lo
  have θd : θ*d ≤ θ₀*d := mul_le_mul_of_nonneg_right t0 dpos.le
  refine ⟨d,x,dpos,dθ.trans t0,eq,lx,dx,gq,⟨y,my,z,mz',dy.trans θd,dz.trans θd,oy,oz⟩,
    n1.trans_le ((min_le_left _ _).trans t0),n2.trans_le ((min_le_left _ _).trans t0),
    n3.trans (by linarith [min_le_left θ b₁]),?_⟩
  -- the depth inequality
  have sB : ‖s‖ ≤ B := mem_closedBall_zero_iff.mp (bB (PS ms))
  have sT : s ∈ closedBall (0:Plane) (B+Q) ∩ {x | X (jacobian u x) = c} :=
    ⟨mem_closedBall_zero_iff.mpr (by linarith),C.lev s (PS ms)⟩
  have Qd : Q*d ≤ Q := by nlinarith
  have xT : x ∈ closedBall (0:Plane) (B+Q) ∩ {x | X (jacobian u x) = c} := by
    refine ⟨mem_closedBall.mpr ?_,lx⟩
    have := dist_triangle x s 0
    rw [dist_zero_right s] at this
    linarith
  have split : x-q = (dist p q-d) • rayDir p q := by
    rw [sub_smul,rayScale]
    nth_rewrite 1 [show x = p-d • rayDir p q from eq_sub_of_add_eq eq.symm]
    abel
  have dpq : 0 < dist p q-d := by linarith
  have dxq : dist x q = dist p q-d := by
    rw [dist_eq_norm,split,norm_smul,rayUnit ne,mul_one,Real.norm_eq_abs,abs_of_pos dpq]
  have ψm := sl s (PS ms)
  have lamψ : lam*‖fderiv ℝ F[u] s‖ ≤ psiOut u s := by
    refine le_trans ?_ ψm
    calc lam*‖fderiv ℝ F[u] s‖ ≤ lam*M := by gcongr;exact nb s (PS ms)
      _ = m := by unfold lam;field_simp
  have dd : (Q+2)*d ≤ δ/2 := by
    have := dθ.trans t4
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have lowD := dep K p q s x y z (rayDir p q) (tauOut u s) d (θ*d) (psiOut u s) lam dpos hl C.hk mz.2.2.1.1
    sT xT lx (nT x xT) (nT s sT) (by nlinarith) (by linarith) eq (rayUnit ne)
    (dist_pos.mp (by rw [dxq];exact dpq)) (by rw [dxq];exact split) ne' rfl lamψ oy.le oz.le (by
      rintro w (rfl|rfl)
      · exact ⟨C.lev _ (h.P₀S my),dy,h.P₀K my⟩
      · exact ⟨C.lev _ (h.P₀S mz'),dz,h.P₀K mz'⟩)
  refine le_trans ?_ lowD
  have e1 : dist (rayDir p q) (tauOut u s)/lam+A*(dist x s+d)/(lam*m₀) ≤ θ₀/2 := by
    have a1 : dist (rayDir p q) (tauOut u s) ≤ θ := (n1.trans_le (min_le_left _ _)).le
    have a2 : dist x s+d ≤ (Q+1)*θ := by nlinarith
    calc _ ≤ θ/lam+A*((Q+1)*θ)/(lam*m₀) := by gcongr
      _ = E₁*θ := by unfold E₁;field_simp
      _ ≤ E₁*(θ₀/(2*E₁)) := by gcongr
      _ = _ := by field_simp
  have e2 : (G+c/(2*dist x q))*(θ*d)^2 ≤ θ₀/2*(m*d^2/2) := by
    have cp := C.cp
    have b1 : a ≤ 2*dist x q := by rw [dxq];linarith
    calc _ ≤ (G+c/a)*(θ*d)^2 := by gcongr
      _ = E₂*θ*(θ*(m*d^2/2)) := by unfold E₂;field_simp
      _ ≤ E₂*θ*(1*(m*d^2/2)) := by gcongr
      _ ≤ E₂*(θ₀/(2*E₂))*(1*(m*d^2/2)) := by gcongr
      _ = _ := by field_simp
  have pψ : 0 < psiOut u s := hm.trans_le ψm
  have e3 : θ₀/2*(m*d^2/2) ≤ θ₀/2*(psiOut u s*d^2/2) := by gcongr;exact ψm
  have e4 := mul_le_mul_of_nonneg_right e1 (show 0 ≤ psiOut u s*d^2/2 by positivity)
  linarith
#print axioms Curve.curv
#print axioms Inward.deep
