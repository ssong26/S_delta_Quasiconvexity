import MCoord
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

theorem firstBudget {η ζ ψ ψ' d r h : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (z1 : ζ ≤ 1/2) (z2 : ζ ≤ η/32)
    (hψ : 0 < ψ) (hψ' : ψ' ≤ (1+ζ)*ψ) (hd : 0 < d) (hr : 0 < r) (rd : r ≤ (1+ζ)*d)
    (dep : (1-ζ)*ψ*d^2/2 ≤ h) : ψ'*r^2/2 ≤ (1+η)*h := by
  have r2 : r^2 ≤ (1+ζ)^2*d^2 := by rw [← mul_pow];exact pow_le_pow_left₀ hr.le rd 2
  have e1 : ψ'*r^2 ≤ (1+ζ)*ψ*((1+ζ)^2*d^2) :=
    (mul_le_mul_of_nonneg_right hψ' (sq_nonneg r)).trans (mul_le_mul_of_nonneg_left r2 (by positivity))
  have p : 0 < ψ*d^2 := by positivity
  have e2 : (1+ζ)^3 ≤ (1+η)*(1-ζ) := by nlinarith only [z1,z2,hζ,hη,mul_pos hζ hη,mul_pos hζ hζ,mul_le_mul_of_nonneg_left z1 (mul_pos hζ hζ).le,mul_le_mul_of_nonneg_left z1 hζ.le,mul_le_mul_of_nonneg_left z1 hη.le]
  have e3 := mul_le_mul_of_nonneg_right e2 p.le
  have e4 := mul_le_mul_of_nonneg_left dep (show 0 ≤ 1+η by linarith)
  linarith

theorem Inward.first (h : Inward u K S c γ P P₀ L) {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (R : ℝ)
    {s₀ : Plane} (m₀ : s₀ ∈ S) (g : ArcChart F[u] s₀) :
    ∃ ρ > (0:ℝ), ∀ η > (0:ℝ), ∃ b > (0:ℝ), ∀ s p q, (s,p,q) ∈ thickPairs u K P c γ a R →
      dist s s₀ ≤ ρ →
      pairError u c (s,p,q) < b → 0 < c-X (jacobian u p) → κ*dist p s ≤ c-X (jacobian u p) →
      ∃ w r : ℝ, dist w (s g.i) < η ∧ 0 < r ∧ r < η ∧ p = g.σ w + r • tauOut u (g.σ w) ∧
        psiOut u (g.σ w)*r^2/2 ≤ (1+η)*slack u c p q ∧ dist p q ≤ L s+η := by
  have C := h.crv
  have PS := h.PP.trans h.P₀S
  obtain ⟨m,hm,sl⟩ := C.slope
  obtain ⟨Q,hQ,dp⟩ := h.deep hκ ha R
  obtain ⟨ρ,hρ,co⟩ := C.coords m₀ g
  have gr := g.hr
  refine ⟨min ρ (g.r/2),by positivity,?_⟩
  intro η hη
  let ζ := min (1/2) (η/32)
  have hζ : 0 < ζ := by positivity
  obtain ⟨δ₁,hd₁,cm⟩ := C.compare hζ
  obtain ⟨δ₂,hd₂,pu⟩ := C.unif C.psiAt (show 0 < ζ*m by positivity)
  obtain ⟨δ₃,hd₃,tu⟩ := C.unif C.tauAt hd₁
  let D := min δ₁ (min δ₂ δ₃)
  have hD : 0 < D := by positivity
  let θ := min ζ (min (δ₁/2) (δ₁/(2*(Q+1))))
  have hθ : 0 < θ := by positivity
  have t1 : θ ≤ ζ := min_le_left _ _
  have t2 : θ ≤ δ₁/2 := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : θ ≤ δ₁/(2*(Q+1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b₁,hb₁,f1⟩ := dp θ hθ
  let ζ' := min (min η δ₁) (min (g.r/2) (D/((g.M:ℝ)+1)))
  have hζ' : 0 < ζ' := by positivity
  obtain ⟨b₂,hb₂,f2⟩ := co ζ' hζ'
  refine ⟨min b₁ b₂,by positivity,?_⟩
  intro s p q mz ds ez gp lo
  obtain ⟨d,x,DD⟩ := f1 s p q mz (ez.trans_le (min_le_left _ _)) gp lo
  have ms := PS mz.1
  have ps : dist p s < b₂ :=
    lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) (ez.trans_le (min_le_right _ _))
  obtain ⟨w,r,hw,hr,eq⟩ := f2 s (ds.trans (min_le_left _ _)) (C.lev s ms) p ps
  have z1 : ζ' ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have z2 : ζ' ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have z3 : ζ' ≤ g.r/2 := (min_le_right _ _).trans (min_le_left _ _)
  have z4 : ζ' ≤ D/((g.M:ℝ)+1) := (min_le_right _ _).trans (min_le_right _ _)
  have s1 := coordDist s s₀ g.i
  have ds' : dist s s₀ ≤ g.r/2 := ds.trans (min_le_right _ _)
  have mi : s g.i ∈ ball (s₀ g.i) g.r := mem_ball.mpr (by linarith)
  have mw : w ∈ ball (s₀ g.i) g.r := mem_ball.mpr (by
    have := dist_triangle w (s g.i) (s₀ g.i);linarith)
  have es : g.σ (s g.i) = s := g.back s (by linarith) ((C.lev s ms).trans (C.lev _ m₀).symm)
  have sσ : dist (g.σ w) s < D := by
    have a := g.lip.dist_le_mul w mw _ mi
    rw [es] at a
    have := (hw.trans_le z4).le
    have M0 : (0:ℝ) ≤ g.M := g.M.2
    rw [le_div_iff₀ (by positivity)] at this
    rcases (dist_nonneg (x := w) (y := s g.i)).eq_or_lt with e|e
    · rw [← e,mul_zero] at a;linarith
    · nlinarith
  have lσ : X (jacobian u (g.σ w)) = c := (g.smooth w mw).2.2.trans (C.lev _ m₀)
  have dx1 : dist x s < δ₁ := by
    have a := DD.dx
    have b := DD.dθ.trans t3
    rw [le_div_iff₀ (by positivity)] at b
    have := DD.hd
    nlinarith
  obtain ⟨rp,rd⟩ := cm s ms x (g.σ w) (rayDir p q) (tauOut u (g.σ w)) d r DD.hd dx1
    (sσ.trans_le (min_le_left _ _)) DD.lev lσ (DD.dir.trans_le (by linarith))
    (tu s ms _ (sσ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))) (hr.trans_le z2)
    (by rw [← eq];linarith) (by rw [← eq];exact DD.eq.symm)
  have ψ1 := pu s ms _ (sσ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have ψ0 : m ≤ psiOut u s := sl s ms
  have pp : 0 < psiOut u s := hm.trans_le ψ0
  rw [Real.dist_eq] at ψ1
  refine ⟨w,r,hw.trans_le z1,rp,(le_abs_self r).trans_lt (hr.trans_le z1),eq,?_,?_⟩
  · refine firstBudget hη hζ (min_le_left _ _) (min_le_right _ _) pp ?_ DD.hd rp rd (le_trans ?_ DD.dep)
    · have := (abs_lt.mp ψ1).2
      nlinarith
    · have : 0 < psiOut u s*d^2 := by have := DD.hd;positivity
      nlinarith
  · have := DD.len
    have : ζ ≤ η/32 := min_le_right _ _
    linarith
#print axioms Inward.first
