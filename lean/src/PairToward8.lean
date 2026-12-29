import SideFacts8
import TowardInterp8
import TowardSize8
import TowardMove8
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 5000000 in
theorem pairToward8 {u : Plane → Plane} {c ε β γ C₀ Λ η m C k M δ : ℝ}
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
    (cs : Real.sqrt (2*c) ≤ N) (cn : c ≤ N)
    (en : 64*R*C ≤ C₀^2) (wl : 64*N*C ≤ Λ) (wl' : 4*N < Λ)
    {z : Plane × Plane} {i j : ℕ} {s e : Plane} 
    (mem : z ∈ class8 u c ε β γ C₀ Λ K (alpha8 u) nearest i j)
    (dir : dist e (rayDir z.1 z.2) ≤ η*Real.sqrt (dy8 i))
    (proj : projection8 e true z.1 s) (lev : s ∈ band8 u c)
    (lo : m*alpha8 u s ≤ psi8 u s) (hi : psi8 u s ≤ C*alpha8 u s)
    (err : |gap8 u c z.1-psi8 u s*dist z.1 s| ≤ psi8 u s*dist z.1 s/10)
    (rad : dist z.1 s ≤ C*Real.sqrt (dy8 i)/Λ)
    (near : dist z.1 s ≤ C*alpha8 u s/Λ^2)
    (al : Λ*Real.sqrt (dy8 i)/2 ≤ alpha8 u s)
    {z' : Plane × Plane} {i' j' : ℕ} {e' : Plane}
    (mem' : z' ∈ class8 u c ε β γ C₀ Λ K (alpha8 u) nearest i' j')
    (dir' : dist e' (rayDir z'.1 z'.2) ≤ η*Real.sqrt (dy8 i'))
    (proj' : projection8 e' true z'.1 s) (lev' : s ∈ band8 u c)
    (lo' : m*alpha8 u s ≤ psi8 u s) (hi' : psi8 u s ≤ C*alpha8 u s)
    (err' : |gap8 u c z'.1-psi8 u s*dist z'.1 s| ≤ psi8 u s*dist z'.1 s/10)
    (rad' : dist z'.1 s ≤ C*Real.sqrt (dy8 i')/Λ)
    (near' : dist z'.1 s ≤ C*alpha8 u s/Λ^2)
    (al' : Λ*Real.sqrt (dy8 i')/2 ≤ alpha8 u s)
    (gap : g ≤ X (jacobian u z.1)-|Y (jacobian u z.1)|)
    (gap' : g ≤ X (jacobian u z'.1)-|Y (jacobian u z'.1)|)
    (lr : dist z.1 z.2 ≤ R)
    (bl : Real.sqrt (tilt u c z.1 z.2) ≤ N*dist z.1 z.2)
    {om om₂ : ℝ} (ep : 0 < η) (tiny : 1024*N^2*η ≤ 1)
    (ho : N*om ≤ η) (ho' : om ≤ 1/2) (ho₂ : om₂*N^2 ≤ η^2)
    (close : dist z'.1 s ≤ om*dist z.1 s)
    (quadU : ∀ x, dist x z.1 ≤ dist z.1 s → ‖fderiv ℝ u x-fderiv ℝ u z.1-
      fderiv ℝ (fderiv ℝ u) z.1 (x-z.1)‖ ≤ P*dist x z.1^2) :
    let f := fun x => X (jacobian u x)
    (∀ x, dist x s < δ → ‖f x-f s-fderiv ℝ f s (x-s)‖ ≤ M*dist x s^2) →
    om₂*tilt u c z.1 z.2*dist z.1 s^2 < tilt u c z'.1 z'.2*dist z'.1 s^2 := by
  intro f quad
  obtain ⟨thin,t,d,a,au,w,r,l,b,_,v,fit,sg⟩ :=
    sideFacts8 pos small ec h₀ hm cp lp hp hΛ wide scale hk hd hM mk
      mem dir proj lev lo hi err rad near al quad
  obtain ⟨thin',t',d',_,_,_,r',l',b',q',v',_,sg'⟩ :=
    sideFacts8 pos small ec h₀ hm cp lp hp hΛ wide scale hk hd hM mk
      mem' dir' proj' lev' lo' hi' err' rad' near' al' quad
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
  let A := Real.sqrt (tilt u c z.1 z.2)
  let B := Real.sqrt (tilt u c z'.1 z'.2)
  have aa : 0 < A := Real.sqrt_pos.mpr t
  have bb : 0 < B := Real.sqrt_pos.mpr t'
  have ae : A^2 = tilt u c z.1 z.2 := Real.sq_sqrt t.le
  have be : B^2 = tilt u c z'.1 z'.2 := Real.sq_sqrt t'.le
  have bin : Real.sqrt (dy8 i) ≤ 2*A := by
    apply Real.sqrt_le_iff.mpr
    have x := mem.2.2.2.1.1
    unfold dy8 at x ⊢
    rw [pow_succ] at x
    exact ⟨by positivity,by nlinarith⟩
  obtain ⟨short,x,y,et⟩ := towardSize8 aa d hn hP (by linarith : P ≤ N) cp lp ep hp rad dir bin wl
  rw [ae] at x y
  have near'': dist z'.1 s ≤ dist z.1 s/2 := by
    linarith [mul_le_mul_of_nonneg_right ho' d.le]
  let D := dist z.1 s-dist z'.1 s
  have dp : 0 < D := by unfold D;linarith
  have dl : D ≤ dist z.1 s := sub_le_self _ d'.le
  have len : D < dist z.1 z.2 := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ N)
    change A ≤ N*dist z.1 z.2 at bl
    nlinarith only [short,bl,mul_le_mul_of_nonneg_left dl (by linarith : 0 ≤ N),
      show 0 < N*dist z.1 s from mul_pos (by linarith) d]
  have j : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.mp hs).2
  have lip (p) : dist (fderiv ℝ u p) (fderiv ℝ u s) ≤ P*dist p s := by
    rw [dist_eq_norm,dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => j.differentiable (by simp) x) (fun x _ => bd x) (mem_univ _) (mem_univ _)
  obtain ⟨n,ne⟩ := pair8Nonzero ec mem.1
  have test := towardInterp8 n ne d lev.2
    (show z.1 = s+dist z.1 s • e by simpa [projection8] using proj) dl hP x y lip quadU
  have gr := (B3proof hs hc ec reg cs z mem.1).2
  have bound := towardTest8 hs hc ec allowedK hP bd mem.1 mem'.1.1.1.1.1
    (by rw [dist_comm];linarith : dist z'.1 z.1 ≤ 2*dist z.1 s)
    dp (by linarith) len gr test
  by_contra! bad
  rw [← ae,← be] at bad
  have sh := towardMove8 proj proj' aa bb hn ep hp close ho ho₂ bad
    (angle.trans (mul_le_mul_of_nonneg_right (by linarith : 2+C+12/g*P ≤ N) sp.le)) et
  have g0 : gap8 u c z.1 ≤ A^2 := by rw [ae]; exact gapTilt8 ec _ mem.1
  have cost := towardBudget8 d pos cp (by linarith : 0 < C₀)
    (by linarith [mul_le_mul_of_nonneg_right lr cp.le] : 64*dist z.1 z.2*C ≤ C₀^2)
    (lt_of_not_ge mem.2.1 : C₀*Real.sqrt ε < gap8 u c z.1)
    (fit.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hi.trans (mul_le_of_le_one_right cp.le au)) (by norm_num : (0:ℝ) ≤ 2)) d.le)) g0
  have gb : N*A+P*(2*dist z.1 s) ≤ 3*N*A := by
    change dist z.1 s ≤ A at r
    nlinarith
  refine towardAbsorb8 d aa dist_nonneg hn cn short bl
    (by unfold D;linarith : dist z.1 s/2 ≤ D) dl tiny sh cost gb ?_
  rw [ae]
  exact bound
#print axioms pairToward8
