import SideFacts8
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 5000000 in
theorem pairAway8 {u : Plane → Plane} {c ε β γ C₀ Λ η m C k M δ : ℝ}
    {K : Set Plane} {nearest : Plane → Plane}
    (pos : 0 < ε) (small : ε < 1/16) (ec : ε < c) (h₀ : 1 ≤ C₀)
    (hm : 0 < m) (cp : 0 < C) (lp : 0 < Λ) (hp : η ≤ 1)
    (hΛ : 2*C ≤ Λ) (wide : 20 ≤ Λ) (scale : 2*C ≤ k*Λ^2)
    (hk : 0 < k) (hd : k < δ) (hM : 0 < M) (mk : 10*M*k ≤ m)
    (hs : ContDiff ℝ ∞ u) (hc : 0 < c) (allowedK : allowed u c K)
    (reg : ∀ x ∈ K, X (jacobian u x) ≤ c)
    {N R g P : ℝ} (hP : 0 < P) (bd : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P)
    (hg : 0 < g) (big : 12 ≤ g*C^2)
    (hn : 1 ≤ N) (np : 2*P ≤ N) (nc : 2+C+12/g*P ≤ N-2)
    (cs : Real.sqrt (2*c) ≤ N) (curv : c*C ≤ N*k)
    (en : 256*R*C ≤ C₀^2) (wl : 1024*N^2 ≤ m*Λ) (wl' : 4*N < Λ)
    {z : Plane × Plane} {i j : ℕ} {s e : Plane} 
    (mem : z ∈ class8 u c ε β γ C₀ Λ K (alpha8 u) nearest i j)
    (dir : dist e (rayDir z.1 z.2) ≤ η*Real.sqrt (dy8 i))
    (proj : projection8 e false z.1 s) (lev : s ∈ band8 u c)
    (lo : m*alpha8 u s ≤ psi8 u s) (hi : psi8 u s ≤ C*alpha8 u s)
    (err : |gap8 u c z.1-psi8 u s*dist z.1 s| ≤ psi8 u s*dist z.1 s/10)
    (rad : dist z.1 s ≤ C*Real.sqrt (dy8 i)/Λ)
    (near : dist z.1 s ≤ C*alpha8 u s/Λ^2)
    (al : Λ*Real.sqrt (dy8 i)/2 ≤ alpha8 u s)
    {z' : Plane × Plane} {i' j' : ℕ} {e' : Plane}
    (mem' : z' ∈ class8 u c ε β γ C₀ Λ K (alpha8 u) nearest i' j')
    (dir' : dist e' (rayDir z'.1 z'.2) ≤ η*Real.sqrt (dy8 i'))
    (proj' : projection8 e' false z'.1 s) (lev' : s ∈ band8 u c)
    (lo' : m*alpha8 u s ≤ psi8 u s) (hi' : psi8 u s ≤ C*alpha8 u s)
    (err' : |gap8 u c z'.1-psi8 u s*dist z'.1 s| ≤ psi8 u s*dist z'.1 s/10)
    (rad' : dist z'.1 s ≤ C*Real.sqrt (dy8 i')/Λ)
    (near' : dist z'.1 s ≤ C*alpha8 u s/Λ^2)
    (al' : Λ*Real.sqrt (dy8 i')/2 ≤ alpha8 u s)
    (gap : g ≤ X (jacobian u z.1)-|Y (jacobian u z.1)|)
    (gap' : g ≤ X (jacobian u z'.1)-|Y (jacobian u z'.1)|)
    (lr : dist z'.1 z'.2 ≤ R)
    (close : dist z'.1 s ≤ dist z.1 s/2)
    (len : 4*ε < gap8 u c z'.1 → dist e' (rayDir z'.1 z'.2) ≤ alpha8 u s/10 →
      dist z'.1 s ≤ k*alpha8 u s →
      k*alpha8 u s < dist z'.1 z'.2 ∧
      ∀ r ∈ Ioo 0 (k*alpha8 u s), psi8 u s*r/2 ≤ gap8 u c (z'.1-r • rayDir z'.1 z'.2)) :
    let f := fun x => X (jacobian u x)
    (∀ x, dist x s < δ → ‖f x-f s-fderiv ℝ f s (x-s)‖ ≤ M*dist x s^2) →
    gap8 u c z.1 ^ 2 ≤ 4*(128*N^2)^2*tilt u c z.1 z.2*tilt u c z'.1 z'.2 := by
  intro f quad
  obtain ⟨thin,t,d,a,au,w,r,l,b,_,v,fit,sg⟩ :=
    sideFacts8 pos small ec h₀ hm cp lp hp hΛ wide scale hk hd hM mk
      mem dir proj lev lo hi err rad near al quad
  obtain ⟨thin',t',d',_,_,_,r',l',b',q',v',_,sg'⟩ :=
    sideFacts8 pos small ec h₀ hm cp lp hp hΛ wide scale hk hd hM mk
      mem' dir' proj' lev' lo' hi' err' rad' near' al' quad
  obtain ⟨L,grow⟩ := len thin' q' (by linarith)
  let S := Real.sqrt (tilt u c z.1 z.2) + Real.sqrt (tilt u c z'.1 z'.2)
  have sp : 0 < S := by unfold S;positivity
  have ls : Λ*S ≤ 4*alpha8 u s := by unfold S;linarith
  have ns : N*S < alpha8 u s := by linarith [mul_lt_mul_of_pos_right wl' sp]
  have fp : 0 < ‖fderiv ℝ f s‖ := by
    by_contra! zero
    have eq := le_antisymm zero (norm_nonneg _)
    have y : fderiv ℝ f s = 0 := norm_eq_zero.mp eq
    change 0 < |fderiv ℝ f s (topRay8 u s)| at w
    simp [y] at w
  have sn : ‖fderiv ℝ f s‖*((2+C+12/g*P)*S) < psi8 u s := by
    rw [psiScale8 (u := u) s fp]
    exact mul_lt_mul_of_pos_left (by linarith [mul_le_mul_of_nonneg_right nc sp.le]) fp
  have ds := dist_triangle_right z.1 z'.1 s
  have angle := sideAngle8 hs ec hg big cp.le hP bd reg mem.1 mem'.1 gap gap'
    sg sg' v v' (by linarith) sn
  have sh := awayMove8 proj proj' (by linarith) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (angle.trans (mul_le_mul_of_nonneg_right nc sp.le)) v'
  have g₁ := (B3proof hs hc ec reg cs z' mem'.1).2
  refine awayPoint8 hs hc ec allowedK hP bd mem'.1 mem.1.1.1.1.1
    (by linarith : dist z.1 z'.1 ≤ 2*dist z.1 s) d
    (D := dist z.1 s-dist z'.1 s) (by linarith) (by linarith) l L w hn np ?_ ?_ grow
    (by linarith) (gapTilt8 ec _ mem.1) fit t'.le g₁ ?_ sh
  · linarith only [mul_le_mul_of_nonneg_left hi hc.le,mul_le_mul_of_nonneg_right curv a.le]
  · exact awayBudget8 pos w (hi.trans (mul_le_of_le_one_right cp.le au)) dist_nonneg
      (by linarith : 0 < C₀)
      (by linarith [mul_le_mul_of_nonneg_right lr cp.le]) (lt_of_not_ge mem.2.1) fit
  · change 256*N^2*S ≤ _
    linarith only [mul_le_mul_of_nonneg_right wl sp.le,mul_le_mul_of_nonneg_left ls hm.le,lo]
#print axioms pairAway8
